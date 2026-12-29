#!/usr/bin/env python3
"""Read verification outputs in data/, export data/metrics.json, numbers.tex, and booktabs tables."""
from __future__ import annotations

import ast
import importlib.util
import json
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
TEX_DIR = ROOT / "paper_source"
TAB_DIR = TEX_DIR / "tables"


def load_json(name: str) -> dict:
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def parse_rank4_log() -> dict:
    txt = (DATA / "rank4_replay.log").read_text(encoding="utf-8")

    def grab_int(pat: str) -> int:
        m = re.search(pat, txt)
        if not m:
            raise RuntimeError(f"missing pattern in rank4_replay.log: {pat}")
        return int(m.group(1))

    def grab_str(pat: str) -> str:
        m = re.search(pat, txt)
        if not m:
            raise RuntimeError(f"missing pattern in rank4_replay.log: {pat}")
        return m.group(1)

    m_term = re.search(r"terminal configurations (\d+) (\{[^\n]+\})", txt)
    if not m_term:
        raise RuntimeError("missing terminal configurations line")
    by_deg_raw = ast.literal_eval(m_term.group(2))
    by_deg = {str(k): int(v) for k, v in sorted(by_deg_raw.items())}

    m_led = re.search(r"ledger (\{[^\n]+\})", txt)
    if not m_led:
        raise RuntimeError("missing ledger line")
    led = ast.literal_eval(m_led.group(1))

    m_sq = re.search(r"small quotient checks (\{[^\n]+\})", txt)
    if not m_sq:
        raise RuntimeError("missing small quotient checks line")
    sq = ast.literal_eval(m_sq.group(1))

    m_prim = re.search(r"PRIM\(5\.\.12,2\) raw order worst ppm: (\d+) (\{[^\n]+\})", txt)
    if not m_prim:
        raise RuntimeError("missing PRIM line")
    prim_by_m = {str(k): int(v) for k, v in sorted(ast.literal_eval(m_prim.group(2)).items())}

    m_outer = re.search(r"rank 4 b=5 integer grid (\d+) boxes (\d+) depth (\d+) pruning \[([^\]]+)\]", txt)
    if not m_outer:
        raise RuntimeError("missing outer five line")
    outer_leaves = int(m_outer.group(2)) // 2 + 1  # binary cover leaves

    m_tamp = re.search(r"tampers rejected: (\d+)", txt)
    m_c2 = re.search(r"coset cover 2 \[(\d+),", txt)
    m_c3 = re.search(r"coset cover 3 \[(\d+),", txt)
    m_b44 = re.search(r"four-letter blocks 4 \{'boxes': (\d+),", txt)
    m_b54 = re.search(r"four-letter blocks 5 \{'boxes': (\d+),", txt)
    m_b64 = re.search(r"four-letter blocks 6 \{'boxes': (\d+),", txt)
    m_b55 = re.search(r"five blocks of five \{'boxes': (\d+),", txt)
    m_cap = re.search(r"eight pairs log margins ppm (\d+) (\d+)", txt)

    # Compute exact Corollary 1 and Corollary 2 ratios directly from rank4 verifier module.
    mod_path = ROOT / "verification" / "rank4" / "diag82_prim_and_diag_lift.py"
    spec = importlib.util.spec_from_file_location("diag82_mod", str(mod_path))
    mod = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(mod)
    c1_raw = mod.verify_corollary1()
    c2_raw = mod.verify_corollary2()

    cor1 = []
    for row in c1_raw:
        qf = Fraction(row["Q_value"])
        pf = Fraction(row["per_value"])
        ratio = qf / pf
        cor1.append({
            "name": row["name"],
            "n": row["n"],
            "group_order": row["group_order"],
            "chi_deg": row["chi_deg"],
            "rank_B": row["rank_B"],
            "rank_A": row["rank_B_plus_D"],
            "subsets": row["subsets_checked"],
            "irrep_terms": row["irrep_terms_checked"],
            "margin": row["margin"],
            "ratio_float": float(ratio),
            "ratio_dec4": f"{float(ratio):.4f}",
        })
    per_m = Fraction(c2_raw["per_M_A"])
    per_abs_hi = Fraction(c2_raw["per_abs_M_A_hi"])
    per_a = Fraction(c2_raw["per_A"])
    cor2 = {
        "group": "S_3wrS_3",
        "rank_B": c2_raw["rank_B"],
        "rank_A": c2_raw["rank_A"],
        "per_M": c2_raw["per_M_A"],
        "per_abs_M_hi": c2_raw["per_abs_M_A_hi"],
        "per_A": c2_raw["per_A"],
        "signed_ratio_float": float(per_m / per_a),
        "signed_ratio_dec4": f"{float(per_m / per_a):.4f}",
        "modulus_ratio_hi_float": float(per_abs_hi / per_a),
        "modulus_ratio_hi_dec4": f"{float(per_abs_hi / per_a):.4f}",
    }

    ledger_entries = sum(led.values())
    term_total = int(m_term.group(1))
    return {
        "base_max": 9,
        "win_min": 10,
        "win_max": 32,
        "tail_min": 33,
        "tampers_rejected": int(m_tamp.group(1)),
        "certificates": {
            "binary_6_d1_ppm": grab_int(r"binary 6 projection 1 ratio upper ppm (\d+)"),
            "binary_7_d4_ppm": grab_int(r"binary 7 projection 4 ratio upper ppm (\d+)"),
            "binary_7_ext_ppm": grab_int(r"binary 7 projection 0 ratio upper ppm (\d+)"),
            "s34_nonzero_ppm": grab_int(r"four triples, twice the nonzero sector upper ppm (\d+)"),
            "s35_nonzero_ppm": grab_int(r"cubic scale bound \S+ R4\(15\) floor \d+ ratio upper ppm (\d+)"),
            "s35_r4_floor": grab_int(r"R4\(15\) floor (\d+)"),
            "eight_pairs_log_margin_low_ppm": int(m_cap.group(1)),
            "eight_pairs_log_margin_high_ppm": int(m_cap.group(2)),
            "diag82_cs_ppm": grab_int(r"DIAG\(8,2\) CS ratio upper ppm: (\d+)"),
            "diag82_bregman_boxes": grab_int(r"DIAG\(8,2\) Bregman-Minc m=8 boxes: (\d+)"),
            "diag82_bregman_ppm": grab_int(r"DIAG\(8,2\) Bregman-Minc m=8 boxes: \d+ ppm: (\d+)"),
            "prim_worst_ppm": int(m_prim.group(1)),
            "prim_by_m_ppm": prim_by_m,
            "fidelity_floor": grab_str(r"fidelity floor (\d+/\d+)"),
            "three_fours_boxes": grab_int(r"three fours (\d+)"),
            "four_fours_boxes": int(m_b44.group(1)),
            "five_fours_boxes": int(m_b54.group(1)),
            "six_fours_boxes": int(m_b64.group(1)),
            "five_fives_boxes": int(m_b55.group(1)),
            "coset_m2_nodes": int(m_c2.group(1)),
            "coset_m3_nodes": int(m_c3.group(1)),
            "outer_grid": int(m_outer.group(1)),
            "outer_boxes": int(m_outer.group(2)),
            "outer_leaves": outer_leaves,
            "outer_depth": int(m_outer.group(3)),
        },
        "intransitive": {
            "total_configs": term_total,
            "total_ledger_entries": ledger_entries,
            "extra_split_entries": ledger_entries - term_total,
            "by_degree": by_deg,
            "ledger": led,
            "surviving_after_joint_order": term_total - led["joint order"],
            "small_quotient_checks": sq,
            "small_quotient_total": sum(sq.values()),
        },
        "corollaries": {
            "cor1": cor1,
            "cor2": cor2,
        },
    }


def fmt_int(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def main() -> None:
    ast_res = load_json("ast_audit.json")
    rank4 = parse_rank4_log()
    c_signed = load_json("cubic_signed.json")
    c_mod_rank = load_json("cubic_modulus_rank.json")
    c_mod_b6 = load_json("cubic_modulus_b6.json")["modulus_b6_and_b7"]
    w_2c = load_json("wreath_2core.json")
    w_all = load_json("wreath_all.json")
    spec = load_json("spectral_regimes.json")
    b_n5 = load_json("base_n5.json")
    b_n6 = load_json("base_n6.json")
    b_n7 = load_json("base_n7_trans.json")

    signed_gap_f = Fraction(c_signed["final_gap"])
    kappa_ub_ppm = float(Fraction(w_2c["wreath_sector_b00"]["kappa_w702_ub_dec"])) * 1e6
    color_sizes = w_2c["two_core_spectral"]["color_layer_matrices"]

    metrics = {
        "ast": ast_res,
        "rank4": rank4,
        "cubic": {
            "linear_rank": {
                "signed_slope": "313/500",
                "signed_margin_exp": 1250,
                "signed_taylor_terms": 1200,
                "signed_phys_prefixes": c_signed["phys_prefixes"],
                "signed_phys_cells": c_signed["phys_cells"],
                "signed_can_inc": c_signed["can_increments"],
                "signed_spec_cells": c_signed["spec_cells"],
                "signed_packet_nodes": c_signed["packet_nodes"],
                "signed_gap": c_signed["final_gap"],
                "signed_gap_ppm": float(signed_gap_f) * 1e6,
                "modulus_slope": "29/50",
                "modulus_margin_exp": 500,
                "modulus_W_lo": c_mod_rank["W_enclosure_dec"][0],
                "modulus_W_hi": c_mod_rank["W_enclosure_dec"][1],
                "modulus_spec_cost_ub": c_mod_rank["spectral_cost_ub_dec"],
                "modulus_primary_leaves": c_mod_rank["primary_leaves"],
                "modulus_primary_max_depth": c_mod_rank["primary_max_depth"],
                "modulus_primary_floor_1e12": c_mod_rank["primary_min_floor_1e12"],
                "modulus_alt_leaves": c_mod_rank["alt_vcoord_leaves"],
                "modulus_alt_max_depth": c_mod_rank["alt_vcoord_max_depth"],
                "modulus_alt_floor_1e12": c_mod_rank["alt_vcoord_min_floor_1e12"],
                "complex_b4_r2_per_M": c_mod_rank["complex_b4_r2_per_M"],
                "complex_b4_r2_per_absM": c_mod_rank["complex_b4_r2_per_absM"],
                "complex_b4_r2_per_A": c_mod_rank["complex_b4_r2_per_A"],
                "wreath_kappa_ub": w_2c["wreath_sector_b00"]["kappa_w702_ub_dec"],
                "wreath_kappa_ub_ppm": kappa_ub_ppm,
                "wreath_sector_margin": w_2c["wreath_sector_b00"]["w601_sector_b00_upgrade_313_500_margin"],
                "wreath_all_slope": "9/25",
                "wreath_all_margin_lb": "0.0194",
            },
            "modulus_b6": {
                "verts_full": c_mod_b6["b6_vertices_full_vs_min"][0],
                "verts_min": c_mod_b6["b6_vertices_full_vs_min"][1],
                "pairs_full": c_mod_b6["b6_pairs_checked"],
                "min_15e12_F": c_mod_b6["b6_min_15e12_F"],
                "b7_max_m": "9/20",
                "b7_band_lo": "9/25",
                "b7_band_hi": "1/2",
                "b7_slack": c_mod_b6["eq21_slack"],
            },
        },
        "spectral": {
            "block_cap": "43/15",
            "intervals_a": 6000,
            "intervals_b": 2000,
            "polytope_bounds_1e7": spec["spectral_43_15"]["polytope_bounds_upward_1e7"],
            "op_delta": "1/2",
            "connected_maps": spec["op_norm_lieb_half"]["connected_maps_checked_n2_to_6"],
            "two_core_sizes": [
                color_sizes["n3"]["size"],
                color_sizes["n4"]["size"],
                color_sizes["n5"]["size"],
            ],
        },
        "small_orders": {
            "n5_subgroups": b_n5["embedded_subgroups"],
            "n5_classes": b_n5["conjugacy_classes"],
            "n5_pairs": 78,
            "n6_subgroups": b_n6["subgroups"],
            "n6_classes": b_n6["classes"],
            "n6_pairs": b_n6["irreps_Qzeta60_certified"],
            "n7_trans_classes": b_n7["transitive_groups_verified"],
            "n7_trans_pairs": b_n7["total_irreps_verified"],
            "n7_fano_cols": b_n7["fano_38_rank"],
            "n7_intrans_classes": 89,
            "n7_intrans_pairs": 625,
            "n7_total_classes": 96,
            "n7_total_pairs": 679,
        },
    }

    (DATA / "metrics.json").write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    rc = rank4["certificates"]
    ri = rank4["intransitive"]
    rl = ri["ledger"]
    rs = ri["small_quotient_checks"]
    cor1 = rank4["corollaries"]["cor1"]
    cor2 = rank4["corollaries"]["cor2"]
    lr = metrics["cubic"]["linear_rank"]
    mb = metrics["cubic"]["modulus_b6"]
    sp = metrics["spectral"]
    so = metrics["small_orders"]

    macro_rows = [
        ("numAstFiles", str(ast_res["files_audited"]), "ast.files_audited"),
        ("numAstTampers", str(ast_res["tampers_rejected"]), "ast.tampers_rejected"),
        ("numRankFourTampers", str(rank4["tampers_rejected"]), "rank4.tampers_rejected"),
        ("numBaseMax", str(rank4["base_max"]), "rank4.base_max"),
        ("numWinMin", str(rank4["win_min"]), "rank4.win_min"),
        ("numWinMax", str(rank4["win_max"]), "rank4.win_max"),
        ("numTailMin", str(rank4["tail_min"]), "rank4.tail_min"),
        ("numTermTotal", fmt_int(ri["total_configs"]), "rank4.intransitive.total_configs"),
        ("numTermDegTen", str(ri["by_degree"]["10"]), "rank4.intransitive.by_degree.10"),
        ("numTermDegMax", fmt_int(ri["by_degree"]["32"]), "rank4.intransitive.by_degree.32"),
        ("numLedJointOrder", fmt_int(rl["joint order"]), "rank4.intransitive.ledger.joint_order"),
        ("numLedSurviving", str(ri["surviving_after_joint_order"]), "rank4.intransitive.surviving_after_joint_order"),
        ("numLedRepMarked", str(rl["repeated marked"]), "rank4.intransitive.ledger.repeated_marked"),
        ("numTermLedgerEntries", fmt_int(ri["total_ledger_entries"]), "rank4.intransitive.total_ledger_entries"),
        ("numTermLedgerExtra", str(ri["extra_split_entries"]), "rank4.intransitive.extra_split_entries"),
        ("numLedQuotOrder", str(rl["quotient order"]), "rank4.intransitive.ledger.quotient_order"),
        ("numLedRefinedOrder", str(rl["refined order"]), "rank4.intransitive.ledger.refined_order"),
        ("numLedGraph", str(rl["graph"]), "rank4.intransitive.ledger.graph"),
        ("numLedFaithFive", str(rl["faithful five"]), "rank4.intransitive.ledger.faithful_five"),
        ("numLedAffEight", str(rl["affine eight"]), "rank4.intransitive.ledger.affine_eight"),
        ("numLedAffNine", str(rl["affine nine"]), "rank4.intransitive.ledger.affine_nine"),
        ("numLedTwoPrim", str(rl["two primitive blocks"]), "rank4.intransitive.ledger.two_primitive_blocks"),
        ("numLedWreathCS", str(rl["wreath Cauchy"]), "rank4.intransitive.ledger.wreath_Cauchy"),
        ("numLedFivePairs", str(rl["five pairs"]), "rank4.intransitive.ledger.five_pairs"),
        ("numLedSmallLinks", str(rl["small links"]), "rank4.intransitive.ledger.small_links"),
        ("numSmallTriples", str(ri["small_quotient_total"]), "rank4.intransitive.small_quotient_total"),
        ("numSqTwoGroup", str(rs["2-group"]), "rank4.intransitive.small_quotient_checks.2_group"),
        ("numSqThreeGroup", str(rs["3-group"]), "rank4.intransitive.small_quotient_checks.3_group"),
        ("numSqSThreeTop", str(rs["S3 top"]), "rank4.intransitive.small_quotient_checks.S3_top"),
        ("numSqOrderTwelve", str(rs["order twelve"]), "rank4.intransitive.small_quotient_checks.order_twelve"),
        ("numSqIndexFour", str(rs["index four"]), "rank4.intransitive.small_quotient_checks.index_four"),
        ("numFidelityFloor", rc["fidelity_floor"], "rank4.certificates.fidelity_floor"),
        ("numBoxesThreeFour", str(rc["three_fours_boxes"]), "rank4.certificates.three_fours_boxes"),
        ("numBoxesFourFour", str(rc["four_fours_boxes"]), "rank4.certificates.four_fours_boxes"),
        ("numBoxesFiveFour", fmt_int(rc["five_fours_boxes"]), "rank4.certificates.five_fours_boxes"),
        ("numBoxesSixFour", fmt_int(rc["six_fours_boxes"]), "rank4.certificates.six_fours_boxes"),
        ("numBoxesFiveFive", fmt_int(rc["five_fives_boxes"]), "rank4.certificates.five_fives_boxes"),
        ("numNodesCosetTwo", fmt_int(rc["coset_m2_nodes"]), "rank4.certificates.coset_m2_nodes"),
        ("numNodesCosetThree", fmt_int(rc["coset_m3_nodes"]), "rank4.certificates.coset_m3_nodes"),
        ("numPpmBSix", fmt_int(rc["binary_6_d1_ppm"]), "rank4.certificates.binary_6_d1_ppm"),
        ("numPpmBSeven", fmt_int(rc["binary_7_d4_ppm"]), "rank4.certificates.binary_7_d4_ppm"),
        ("numPpmBSevenExt", fmt_int(rc["binary_7_ext_ppm"]), "rank4.certificates.binary_7_ext_ppm"),
        ("numPpmSThreeFour", fmt_int(rc["s34_nonzero_ppm"]), "rank4.certificates.s34_nonzero_ppm"),
        ("numPpmSThreeFive", fmt_int(rc["s35_nonzero_ppm"]), "rank4.certificates.s35_nonzero_ppm"),
        ("numFloorRFifteen", fmt_int(rc["s35_r4_floor"]), "rank4.certificates.s35_r4_floor"),
        ("numLogCapLow", fmt_int(rc["eight_pairs_log_margin_low_ppm"]), "rank4.certificates.eight_pairs_log_margin_low_ppm"),
        ("numLogCapHigh", fmt_int(rc["eight_pairs_log_margin_high_ppm"]), "rank4.certificates.eight_pairs_log_margin_high_ppm"),
        ("numPpmDiagCS", fmt_int(rc["diag82_cs_ppm"]), "rank4.certificates.diag82_cs_ppm"),
        ("numBoxesDiagBM", str(rc["diag82_bregman_boxes"]), "rank4.certificates.diag82_bregman_boxes"),
        ("numPpmDiagBM", fmt_int(rc["diag82_bregman_ppm"]), "rank4.certificates.diag82_bregman_ppm"),
        ("numPpmPrimWorst", fmt_int(rc["prim_worst_ppm"]), "rank4.certificates.prim_worst_ppm"),
        ("numOuterGrid", fmt_int(rc["outer_grid"]), "rank4.certificates.outer_grid"),
        ("numOuterBoxes", fmt_int(rc["outer_boxes"]), "rank4.certificates.outer_boxes"),
        ("numOuterLeaves", fmt_int(rc["outer_leaves"]), "rank4.certificates.outer_leaves"),
        ("numOuterDepth", str(rc["outer_depth"]), "rank4.certificates.outer_depth"),
        ("numSignedSlope", lr["signed_slope"], "cubic.linear_rank.signed_slope"),
        ("numSignedMarginExp", fmt_int(lr["signed_margin_exp"]), "cubic.linear_rank.signed_margin_exp"),
        ("numSignedTaylorTerms", fmt_int(lr["signed_taylor_terms"]), "cubic.linear_rank.signed_taylor_terms"),
        ("numSignedPhysPrefixes", fmt_int(lr["signed_phys_prefixes"]), "cubic.linear_rank.signed_phys_prefixes"),
        ("numSignedPhysCells", str(lr["signed_phys_cells"]), "cubic.linear_rank.signed_phys_cells"),
        ("numSignedCanInc", fmt_int(lr["signed_can_inc"]), "cubic.linear_rank.signed_can_inc"),
        ("numSignedSpecCells", fmt_int(lr["signed_spec_cells"]), "cubic.linear_rank.signed_spec_cells"),
        ("numSignedPacketNodes", fmt_int(lr["signed_packet_nodes"]), "cubic.linear_rank.signed_packet_nodes"),
        ("numSignedFinalGap", lr["signed_gap"], "cubic.linear_rank.signed_gap"),
        ("numModSlope", lr["modulus_slope"], "cubic.linear_rank.modulus_slope"),
        ("numModMarginExp", str(lr["modulus_margin_exp"]), "cubic.linear_rank.modulus_margin_exp"),
        ("numModWLo", lr["modulus_W_lo"], "cubic.linear_rank.modulus_W_lo"),
        ("numModWHi", lr["modulus_W_hi"], "cubic.linear_rank.modulus_W_hi"),
        ("numModSpecCostUb", lr["modulus_spec_cost_ub"], "cubic.linear_rank.modulus_spec_cost_ub"),
        ("numModLeaves", fmt_int(lr["modulus_primary_leaves"]), "cubic.linear_rank.modulus_primary_leaves"),
        ("numModMaxDepth", str(lr["modulus_primary_max_depth"]), "cubic.linear_rank.modulus_primary_max_depth"),
        ("numModFloor", fmt_int(lr["modulus_primary_floor_1e12"]), "cubic.linear_rank.modulus_primary_floor_1e12"),
        ("numModAltLeaves", fmt_int(lr["modulus_alt_leaves"]), "cubic.linear_rank.modulus_alt_leaves"),
        ("numModAltMaxDepth", str(lr["modulus_alt_max_depth"]), "cubic.linear_rank.modulus_alt_max_depth"),
        ("numModAltFloor", fmt_int(lr["modulus_alt_floor_1e12"]), "cubic.linear_rank.modulus_alt_floor_1e12"),
        ("numModCtrlPerM", fmt_int(lr["complex_b4_r2_per_M"]), "cubic.linear_rank.complex_b4_r2_per_M"),
        ("numModCtrlPerAbsM", fmt_int(lr["complex_b4_r2_per_absM"]), "cubic.linear_rank.complex_b4_r2_per_absM"),
        ("numModCtrlPerA", fmt_int(lr["complex_b4_r2_per_A"]), "cubic.linear_rank.complex_b4_r2_per_A"),
        ("numWreathKappaUb", lr["wreath_kappa_ub"], "cubic.linear_rank.wreath_kappa_ub"),
        ("numWreathSectorMargin", lr["wreath_sector_margin"], "cubic.linear_rank.wreath_sector_margin"),
        ("numWreathAllSlope", lr["wreath_all_slope"], "cubic.linear_rank.wreath_all_slope"),
        ("numWreathAllMargin", lr["wreath_all_margin_lb"], "cubic.linear_rank.wreath_all_margin_lb"),
        ("numBSixVertsFull", fmt_int(mb["verts_full"]), "cubic.modulus_b6.verts_full"),
        ("numBSixVertsMin", fmt_int(mb["verts_min"]), "cubic.modulus_b6.verts_min"),
        ("numBSixPairsFull", fmt_int(mb["pairs_full"]), "cubic.modulus_b6.pairs_full"),
        ("numBSixMinF", fmt_int(mb["min_15e12_F"]), "cubic.modulus_b6.min_15e12_F"),
        ("numBSevenMaxM", mb["b7_max_m"], "cubic.modulus_b6.b7_max_m"),
        ("numBSevenBandLo", mb["b7_band_lo"], "cubic.modulus_b6.b7_band_lo"),
        ("numBSevenBandHi", mb["b7_band_hi"], "cubic.modulus_b6.b7_band_hi"),
        ("numBSevenSlack", mb["b7_slack"], "cubic.modulus_b6.b7_slack"),
        ("numSpecBlockCap", sp["block_cap"], "spectral.block_cap"),
        ("numSpecIntervalsA", fmt_int(sp["intervals_a"]), "spectral.intervals_a"),
        ("numSpecIntervalsB", fmt_int(sp["intervals_b"]), "spectral.intervals_b"),
        ("numSpecOpDelta", sp["op_delta"], "spectral.op_delta"),
        ("numSpecTreesCount", fmt_int(sp["connected_maps"]), "spectral.connected_maps"),
        ("numTwoCoreColorSizes", ", ".join(str(x) for x in sp["two_core_sizes"]), "spectral.two_core_sizes"),
        ("numNFiveSubgroups", str(so["n5_subgroups"]), "small_orders.n5_subgroups"),
        ("numNFiveClasses", str(so["n5_classes"]), "small_orders.n5_classes"),
        ("numNFivePairs", str(so["n5_pairs"]), "small_orders.n5_pairs"),
        ("numNSixSubgroups", fmt_int(so["n6_subgroups"]), "small_orders.n6_subgroups"),
        ("numNSixClasses", str(so["n6_classes"]), "small_orders.n6_classes"),
        ("numNSixPairs", str(so["n6_pairs"]), "small_orders.n6_pairs"),
        ("numNSevenTransClasses", str(so["n7_trans_classes"]), "small_orders.n7_trans_classes"),
        ("numNSevenTransPairs", str(so["n7_trans_pairs"]), "small_orders.n7_trans_pairs"),
        ("numNSevenFanoCols", str(so["n7_fano_cols"]), "small_orders.n7_fano_cols"),
        ("numNSevenIntransClasses", str(so["n7_intrans_classes"]), "small_orders.n7_intrans_classes"),
        ("numNSevenIntransPairs", str(so["n7_intrans_pairs"]), "small_orders.n7_intrans_pairs"),
        ("numNSevenTotalClasses", str(so["n7_total_classes"]), "small_orders.n7_total_classes"),
        ("numNSevenTotalPairs", str(so["n7_total_pairs"]), "small_orders.n7_total_pairs"),
    ]

    num_lines = ["% Generated by analysis/export_metrics.py. Do not edit by hand."]
    for name, val, src in macro_rows:
        num_lines.append(f"\\newcommand{{\\{name}}}{{{val}}} % metrics.json: {src}")
    (TEX_DIR / "numbers.tex").write_text("\n".join(num_lines) + "\n", encoding="utf-8")

    TAB_DIR.mkdir(parents=True, exist_ok=True)

    # Table 1: Master summary.
    tab_summary = f"""\\begin{{table}}[tbp]
  \\centering
  \\begin{{threeparttable}}
  \\caption{{Summary of proved theorems, regimes, and verification certificates.}}
  \\label{{tab:summary}}
  \\begin{{tabularx}}{{\\linewidth}}{{@{{}}l >{{\\raggedright\\arraybackslash}}X r r@{{}}}}
    \\toprule
    Result & Statement and regime & Certificate size & Verified slack \\\\
    \\midrule
    Theorem~\\ref{{thm:rank4}} & Generalized Lieb, all \\(n, H \\le S_n, \\chi\\), \\(\\rank(A) \\le 4\\) & {fmt_int(ri["total_configs"])} configs & \\({fmt_int(rc["prim_worst_ppm"])}\\) ppm\\tnote{{a}} \\\\
    Corollary~\\ref{{cor:diag-extension}} & Rank-4 core plus nonnegative diagonal \\(D\\) (all \\(H\\)) & 3 exact witnesses & \\(\\le {cor1[1]["ratio_dec4"]}\\) \\\\
    Corollary~\\ref{{cor:private-psd}} & Rank-4 core plus private PSD blocks (\\(S_a \\wr S_b\\)) & \\(S_3 \\wr S_3\\) witness & \\({cor2["signed_ratio_dec4"]}\\) \\\\
    Theorem~\\ref{{thm:cubic-linear}}(a) & Signed cubic Marcus, \\(\\rank(A) \\le \\frac{{313}}{{500}}b\\) & {fmt_int(lr["signed_packet_nodes"])} nodes & \\({lr["signed_gap"]}\\) \\\\
    Theorem~\\ref{{thm:cubic-linear}}(b) & Modulus cubic Marcus, \\(\\rank(A) \\le \\frac{{29}}{{50}}b\\) & {fmt_int(lr["modulus_primary_leaves"])} rects & \\({fmt_int(lr["modulus_primary_floor_1e12"])}\\times 10^{{-12}}\\) \\\\
    Theorem~\\ref{{thm:cubic-linear}}(c) & Wreath \\((b,0,0)\\) at \\(\\frac{{313}}{{500}}b\\); all \\(H \\le S_3\\wr S_b\\) at \\(\\frac{{9}}{{25}}b\\) & Exact tail + scalar & \\({lr["wreath_sector_margin"]}\\,b\\) \\\\
    Theorem~\\ref{{thm:modulus-b6}} & Strong modulus cubic Marcus, \\(b \\le 6\\) (all ranks) & {fmt_int(mb["verts_full"])} vertices & \\({fmt_int(mb["min_15e12_F"])}\\)\\tnote{{b}} \\\\
    Theorem~\\ref{{thm:modulus-b6}} & Signed cubic Marcus at \\(b = 7\\), band \\([\\frac{{9}}{{25}}, \\frac{{1}}{{2}}]\\) & 12 Bernstein checks & \\({mb["b7_slack"]}\\) \\\\
    Proposition~\\ref{{prop:spectral}} & \\(\\sum \\Pi_i \\preceq \\frac{{43}}{{15}}I\\), 2-core \\(\\rho \\le 1\\), \\(\\delta(R) \\le \\frac{{1}}{{2}}\\) & {fmt_int(sp["intervals_a"] + sp["intervals_b"])} intervals & \\(< 1\\) \\\\
    \\bottomrule
  \\end{{tabularx}}
  \\begin{{tablenotes}}[flushleft]\\footnotesize
    \\item[a] Worst-case raw-order ratio among \\(\\mathrm{{PRIM}}(5\\text{{--}}12,2)\\); all ratios lie below the \\(1{{,}}000{{,}}000\\) ppm validity limit.
    \\item[b] Exact minimum of \\(15 \\times 10^{{12}} F\\) over all {fmt_int(mb["pairs_full"])} vertex pairs.
  \\end{{tablenotes}}
  \\end{{threeparttable}}
\\end{{table}}
"""
    (TAB_DIR / "tab_summary.tex").write_text(tab_summary, encoding="utf-8")

    # Table 2: Rank-4 certificates & corollary witnesses.
    tab_r4 = f"""\\begin{{table}}[tbp]
  \\centering
  \\begin{{threeparttable}}
  \\caption{{Certified zero-float bounds for Theorem~\\ref{{thm:rank4}} and Corollaries~\\ref{{cor:diag-extension}} and~\\ref{{cor:private-psd}}.}}
  \\label{{tab:rank4-certificates}}
  \\begin{{tabular}}{{@{{}}l r r@{{}}}}
    \\toprule
    Family or witness & Cover / subsets & Bound or ratio \\\\
    \\midrule
    \\(S(2,6)\\), \\(d \\le 1\\) & {fmt_int(rc["outer_grid"])} grid & {fmt_int(rc["binary_6_d1_ppm"])} ppm \\\\
    \\(S(2,7)\\), \\(d \\le 4\\) & \\(\\FF_2\\) submodules & {fmt_int(rc["binary_7_d4_ppm"])} ppm \\\\
    7-pair exterior & affine bound & {fmt_int(rc["binary_7_ext_ppm"])} ppm \\\\
    \\(S(3,4)\\) nonzero sector & reversal expansion & {fmt_int(rc["s34_nonzero_ppm"])} ppm \\\\
    \\(S(3,5)\\), \\(|E| \\le 2\\) & \\(R(15) \\ge {fmt_int(rc["s35_r4_floor"])}\\) & {fmt_int(rc["s35_nonzero_ppm"])} ppm \\\\
    Outer-modulus 5 triples & {fmt_int(rc["outer_boxes"])} boxes & depth {rc["outer_depth"]} \\\\
    \\(\\mathrm{{DIAG}}(8,2)\\) CS / BM & {rc["diag82_bregman_boxes"]} boxes (BM) & {fmt_int(rc["diag82_cs_ppm"])} / {fmt_int(rc["diag82_bregman_ppm"])} ppm \\\\
    \\(\\mathrm{{PRIM}}(5\\text{{--}}12,2)\\) worst & \\(m = 6\\) raw order & {fmt_int(rc["prim_worst_ppm"])} ppm \\\\
    Cor.~1: \\(D_4\\) (\\(n=6\\), \\(\\rho_2\\)) & {cor1[0]["subsets"]} subsets & {cor1[0]["ratio_dec4"]} \\\\
    Cor.~1: \\(S_5\\) (\\(n=5\\), \\((3,2)\\)) & {cor1[1]["subsets"]} subsets & {cor1[1]["ratio_dec4"]} \\\\
    Cor.~1: \\(S_3 \\times_{{C_2}} D_4\\) (\\(n=7\\)) & {cor1[2]["subsets"]} subsets & {cor1[2]["ratio_dec4"]} \\\\
    Cor.~2: \\(S_3 \\wr S_3\\) (rank \\(4 \\to 9\\)) & all 8 block subsets & {cor2["signed_ratio_dec4"]} / {cor2["modulus_ratio_hi_dec4"]} \\\\
    \\bottomrule
  \\end{{tabular}}
  \\begin{{tablenotes}}[flushleft]\\footnotesize
    \\item Ratios in ppm are measured against the validity limit \\(1{{,}}000{{,}}000\\) ppm; corollary entries show normalized ratios to \\(\\per(A)\\) over exact \\(\\QQ(i,\\omega)\\).
  \\end{{tablenotes}}
  \\end{{threeparttable}}
\\end{{table}}
"""
    (TAB_DIR / "tab_rank4_certificates.tex").write_text(tab_r4, encoding="utf-8")

    # Table 3: Cubic Marcus and spectral certificates.
    p4 = sp["polytope_bounds_1e7"]
    tab_cub = f"""\\begin{{table}}[tbp]
  \\centering
  \\begin{{threeparttable}}
  \\caption{{Exact zero-float certificate metrics for Theorems~\\ref{{thm:cubic-linear}} and~\\ref{{thm:modulus-b6}} and Proposition~\\ref{{prop:spectral}}.}}
  \\label{{tab:cubic-certificates}}
  \\begin{{tabular}}{{@{{}}l l r@{{}}}}
    \\toprule
    Certificate & Metric & Exact value \\\\
    \\midrule
    Theorem~\\ref{{thm:cubic-linear}}(a) (\\(313b/500\\)) & Packet nodes / final gap & {fmt_int(lr["signed_packet_nodes"])} / \\({lr["signed_gap"]}\\) \\\\
    Theorem~\\ref{{thm:cubic-linear}}(b) (\\(29b/50\\), \\(u\\)) & Leaves / floor (\\(\\times 10^{{12}}\\)) & {fmt_int(lr["modulus_primary_leaves"])} / {fmt_int(lr["modulus_primary_floor_1e12"])} \\\\
    Theorem~\\ref{{thm:cubic-linear}}(b) (\\(29b/50\\), \\(1-u\\)) & Leaves / floor (\\(\\times 10^{{12}}\\)) & {fmt_int(lr["modulus_alt_leaves"])} / {fmt_int(lr["modulus_alt_floor_1e12"])} \\\\
    Theorem~\\ref{{thm:cubic-linear}}(c) \\((b,0,0)\\) & \\(\\kappa\\) upper / margin & {lr["wreath_kappa_ub"]} / \\({lr["wreath_sector_margin"]}\\) \\\\
    Theorem~\\ref{{thm:modulus-b6}} (\\(b \\le 6\\)) & Full / minimal vertices & {fmt_int(mb["verts_full"])} / {fmt_int(mb["verts_min"])} \\\\
    Theorem~\\ref{{thm:modulus-b6}} (\\(b \\le 6\\)) & Pairs / \\(\\min 15\\times 10^{{12}}F\\) & {fmt_int(mb["pairs_full"])} / {fmt_int(mb["min_15e12_F"])} \\\\
    Theorem~\\ref{{thm:modulus-b6}} (\\(b = 7\\)) & Band \\([\\frac{{9}}{{25}}, \\frac{{1}}{{2}}]\\) slack & \\({mb["b7_slack"]}\\) \\\\
    Proposition~\\ref{{prop:spectral}}(a) & Triangle / 5-set (\\(\\times 10^{{-7}}\\)) & {fmt_int(p4["triangle"])} / {fmt_int(p4["five_set"])} \\\\
    Proposition~\\ref{{prop:spectral}}(a) & Odd \\(\\ge 7\\) / vertex (\\(\\times 10^{{-7}}\\)) & {fmt_int(p4["odd_ge7"])} / {fmt_int(p4["vertex"])} \\\\
    Proposition~\\ref{{prop:spectral}}(b) & Color-layer \\(LDL^T\\) sizes & {", ".join(str(x) for x in sp["two_core_sizes"])} (0 neg) \\\\
    Proposition~\\ref{{prop:spectral}}(c) & Connected maps (\\(n=2..6\\)) & {fmt_int(sp["connected_maps"])} \\\\
    \\bottomrule
  \\end{{tabular}}
  \\begin{{tablenotes}}[flushleft]\\footnotesize
    \\item Every entry is produced in exact integer and rational arithmetic by \\file{{verification/replay_all.sh}}.
  \\end{{tablenotes}}
  \\end{{threeparttable}}
\\end{{table}}
"""
    (TAB_DIR / "tab_cubic_certificates.tex").write_text(tab_cub, encoding="utf-8")

    # Table 4: Self-contained small-order base.
    tab_so = f"""\\begin{{table}}[tbp]
  \\centering
  \\begin{{threeparttable}}
  \\caption{{Self-contained small-order subgroup coverage through degree seven.}}
  \\label{{tab:small-orders}}
  \\begin{{tabular}}{{@{{}}l r r r l@{{}}}}
    \\toprule
    Scope & Subgroups & Classes & Irrep pairs & Method \\\\
    \\midrule
    All \\(H \\le S_5\\) & {so["n5_subgroups"]} & {so["n5_classes"]} & {so["n5_pairs"]} & Exact cyclotomic / quadratic certs \\\\
    All \\(H \\le S_6\\) & {fmt_int(so["n6_subgroups"])} & {so["n6_classes"]} & {so["n6_pairs"]} & Exact \\(\\QQ(\\zeta_{{60}})\\) certs \\\\
    Transitive \\(H \\le S_7\\) & 512 & {so["n7_trans_classes"]} & {so["n7_trans_pairs"]} & Exact tables + {so["n7_fano_cols"]}-col Fano cert \\\\
    Intransitive \\(H \\le S_7\\) & 10{{,}}788 & {so["n7_intrans_classes"]} & {so["n7_intrans_pairs"]} & Removal lemma + \\(n \\le 6\\) base \\\\
    \\midrule
    Total \\(S_7\\) & 11{{,}}300 & {so["n7_total_classes"]} & {so["n7_total_pairs"]} & Self-contained (no external \\(S_7\\)) \\\\
    \\bottomrule
  \\end{{tabular}}
  \\begin{{tablenotes}}[flushleft]\\footnotesize
    \\item Prior public Lean~4 claims for \\(S_6\\) and \\(S_7\\) appear in \\citet{{McBee2026S6,McBee2026}}; these certificates serve solely to keep the Theorem~\\ref{{thm:rank4}} base self-contained.
  \\end{{tablenotes}}
  \\end{{threeparttable}}
\\end{{table}}
"""
    (TAB_DIR / "tab_small_orders.tex").write_text(tab_so, encoding="utf-8")

    print(f"EXPORT_OK {len(macro_rows)} macros, 4 tables, data/metrics.json")


if __name__ == "__main__":
    main()
