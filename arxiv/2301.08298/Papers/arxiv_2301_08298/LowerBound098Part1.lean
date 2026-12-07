module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.LowerBoundInfra

/-!
# Unconditional $0.98 \le C^s(S)$ Certified Branch-and-Bound Cover (Part 1 of 5)
-/

public section

namespace Papers.arxiv_2301_08298

private def cert098P1_000 : CsCertBary :=
  .rad 2435 (.spc (.leaf 7) (.leaf 10) (.rad 2300 (.spc (.leaf 6) (.leaf 7) (.leaf 7)) (.spc
  (.leaf 6) (.leaf 7) (.leaf 7)))) (.spc (.leaf 6) (.leaf 9) (.rad 2570 (.leaf 9) (.leaf 7)))

private lemma cert098P1_000_valid :
    checkCsCertBary 98 100 20000 4 4 0 2165 2706 cert098P1_000 = true := by
  decide

private def cert098P1_001 : CsCertBary :=
  .rad 2300 (.leaf 8) (.leaf 8)

private lemma cert098P1_001_valid :
    checkCsCertBary 98 100 20000 5 10 0 2165 2435 cert098P1_001 = true := by
  decide

private def cert098P1_002 : CsCertBary :=
  .rad 2300 (.spc (.leaf 7) (.leaf 7) (.rad 2232 (.leaf 8) (.leaf 7))) (.spc (.leaf 6) (.leaf 6)
  (.leaf 8))

private lemma cert098P1_002_valid :
    checkCsCertBary 98 100 20000 5 11 0 2165 2435 cert098P1_002 = true := by
  decide

private def cert098P1_003 : CsCertBary :=
  .rad 2300 (.spc (.leaf 10) (.rad 2232 (.spc (.leaf 7) (.leaf 8) (.leaf 9)) (.spc (.leaf 7)
  (.leaf 7) (.leaf 8))) (.rad 2232 (.spc (.leaf 8) (.leaf 10) (.rad 2198 (.leaf 9) (.leaf 9)))
  (.spc (.leaf 8) (.leaf 9) (.leaf 10)))) (.spc (.rad 2367 (.leaf 8) (.leaf 8)) (.rad 2367 (.leaf
  9) (.leaf 8)) (.rad 2367 (.spc (.leaf 8) (.leaf 8) (.leaf 10)) (.spc (.leaf 7) (.leaf 8) (.leaf
  8))))

private lemma cert098P1_003_valid :
    checkCsCertBary 98 100 20000 5 10 1 2165 2435 cert098P1_003 = true := by
  decide

private def cert098P1_004 : CsCertBary :=
  .spc (.rad 2570 (.leaf 8) (.leaf 7)) (.rad 2570 (.leaf 7) (.leaf 6)) (.rad 2570 (.spc (.leaf 9)
  (.leaf 9) (.rad 2502 (.leaf 10) (.leaf 9))) (.spc (.leaf 8) (.leaf 6) (.leaf 9)))

private lemma cert098P1_004_valid :
    checkCsCertBary 98 100 20000 4 5 0 2435 2706 cert098P1_004 = true := by
  decide

private def cert098P1_005 : CsCertBary :=
  .rad 2300 (.spc (.leaf 8) (.leaf 10) (.rad 2232 (.leaf 8) (.leaf 8))) (.spc (.leaf 8) (.leaf 10)
  (.rad 2367 (.leaf 8) (.leaf 8)))

private lemma cert098P1_005_valid :
    checkCsCertBary 98 100 20000 5 8 2 2165 2435 cert098P1_005 = true := by
  decide

private def cert098P1_006 : CsCertBary :=
  .rad 2232 (.leaf 10) (.spc (.leaf 7) (.leaf 8) (.leaf 8))

private lemma cert098P1_006_valid :
    checkCsCertBary 98 100 20000 6 18 4 2165 2300 cert098P1_006 = true := by
  decide

private def cert098P1_007 : CsCertBary :=
  .rad 2232 (.spc (.leaf 9) (.rad 2198 (.leaf 9) (.leaf 9)) (.rad 2198 (.leaf 10) (.leaf 10)))
  (.spc (.leaf 9) (.rad 2266 (.leaf 9) (.leaf 9)) (.rad 2266 (.leaf 9) (.leaf 9)))

private lemma cert098P1_007_valid :
    checkCsCertBary 98 100 20000 6 19 4 2165 2300 cert098P1_007 = true := by
  decide

private def cert098P1_008 : CsCertBary :=
  .rad 2232 (.spc (.leaf 10) (.rad 2198 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8)
  (.leaf 8) (.leaf 8))) (.rad 2198 (.leaf 10) (.leaf 10))) (.spc (.rad 2266 (.leaf 9) (.leaf 8))
  (.rad 2266 (.leaf 10) (.leaf 9)) (.rad 2266 (.leaf 9) (.leaf 9)))

private lemma cert098P1_008_valid :
    checkCsCertBary 98 100 20000 6 18 5 2165 2300 cert098P1_008 = true := by
  decide

private def cert098P1_009 : CsCertBary :=
  .spc (.rad 2367 (.spc (.leaf 7) (.leaf 8) (.leaf 8)) (.spc (.leaf 7) (.leaf 8) (.leaf 8))) (.rad
  2367 (.spc (.leaf 9) (.rad 2333 (.leaf 9) (.leaf 9)) (.rad 2333 (.leaf 9) (.leaf 9))) (.spc
  (.leaf 9) (.leaf 10) (.leaf 10))) (.rad 2367 (.spc (.leaf 9) (.leaf 10) (.rad 2333 (.leaf 9)
  (.leaf 9))) (.spc (.leaf 9) (.leaf 9) (.leaf 9)))

private lemma cert098P1_009_valid :
    checkCsCertBary 98 100 20000 5 9 2 2300 2435 cert098P1_009 = true := by
  decide

private def cert098P1_010 : CsCertBary :=
  .rad 2232 (.leaf 9) (.spc (.leaf 7) (.leaf 8) (.leaf 8))

private lemma cert098P1_010_valid :
    checkCsCertBary 98 100 20000 6 16 6 2165 2300 cert098P1_010 = true := by
  decide

private def cert098P1_011 : CsCertBary :=
  .rad 2232 (.spc (.leaf 9) (.rad 2198 (.leaf 9) (.leaf 9)) (.leaf 10)) (.spc (.leaf 9) (.rad 2266
  (.leaf 9) (.leaf 9)) (.leaf 10))

private lemma cert098P1_011_valid :
    checkCsCertBary 98 100 20000 6 17 6 2165 2300 cert098P1_011 = true := by
  decide

private def cert098P1_012 : CsCertBary :=
  .rad 2232 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 9) (.leaf 9))

private lemma cert098P1_012_valid :
    checkCsCertBary 98 100 20000 6 16 7 2165 2300 cert098P1_012 = true := by
  decide

private def cert098P1_013 : CsCertBary :=
  .rad 2367 (.spc (.leaf 7) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 9) (.leaf 9))

private lemma cert098P1_013_valid :
    checkCsCertBary 98 100 20000 6 16 6 2300 2435 cert098P1_013 = true := by
  decide

private def cert098P1_014 : CsCertBary :=
  .rad 2367 (.spc (.leaf 9) (.rad 2333 (.leaf 9) (.leaf 9)) (.leaf 9)) (.spc (.leaf 9) (.leaf 10)
  (.leaf 10))

private lemma cert098P1_014_valid :
    checkCsCertBary 98 100 20000 6 17 6 2300 2435 cert098P1_014 = true := by
  decide

private def cert098P1_015 : CsCertBary :=
  .spc (.leaf 9) (.leaf 10) (.rad 2333 (.leaf 9) (.leaf 10))

private lemma cert098P1_015_valid :
    checkCsCertBary 98 100 20000 6 16 7 2300 2367 cert098P1_015 = true := by
  decide

private def cert098P1_016 : CsCertBary :=
  .spc (.rad 2401 (.leaf 8) (.leaf 9)) (.rad 2401 (.leaf 9) (.leaf 9)) (.rad 2401 (.spc (.leaf 8)
  (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 9)))

private lemma cert098P1_016_valid :
    checkCsCertBary 98 100 20000 6 16 7 2367 2435 cert098P1_016 = true := by
  decide

private def cert098P1_017 : CsCertBary :=
  .rad 2570 (.spc (.leaf 8) (.rad 2502 (.leaf 8) (.leaf 8)) (.rad 2502 (.leaf 8) (.leaf 9))) (.spc
  (.leaf 8) (.rad 2638 (.leaf 8) (.leaf 8)) (.rad 2638 (.leaf 10) (.leaf 10)))

private lemma cert098P1_017_valid :
    checkCsCertBary 98 100 20000 5 8 2 2435 2706 cert098P1_017 = true := by
  decide

private def cert098P1_018 : CsCertBary :=
  .rad 2570 (.spc (.rad 2502 (.spc (.leaf 7) (.leaf 8) (.leaf 8)) (.leaf 9)) (.rad 2502 (.spc
  (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))) (.rad 2502 (.spc (.leaf 8)
  (.leaf 9) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8)))) (.spc (.rad 2638 (.leaf 9) (.leaf
  8)) (.rad 2638 (.leaf 9) (.leaf 7)) (.rad 2638 (.spc (.leaf 7) (.leaf 7) (.leaf 7)) (.leaf 9)))

private lemma cert098P1_018_valid :
    checkCsCertBary 98 100 20000 5 9 2 2435 2706 cert098P1_018 = true := by
  decide

private def cert098P1_019 : CsCertBary :=
  .rad 2502 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 8) (.leaf 9) (.rad 2536 (.leaf 8)
  (.leaf 9)))

private lemma cert098P1_019_valid :
    checkCsCertBary 98 100 20000 6 16 6 2435 2570 cert098P1_019 = true := by
  decide

private def cert098P1_020 : CsCertBary :=
  .rad 2502 (.spc (.leaf 8) (.leaf 8) (.leaf 10)) (.spc (.leaf 9) (.leaf 8) (.rad 2536 (.leaf 8)
  (.leaf 9)))

private lemma cert098P1_020_valid :
    checkCsCertBary 98 100 20000 6 17 6 2435 2570 cert098P1_020 = true := by
  decide

private def cert098P1_021 : CsCertBary :=
  .spc (.rad 2468 (.leaf 10) (.leaf 10)) (.rad 2468 (.leaf 10) (.leaf 10)) (.rad 2468 (.spc (.leaf
  9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9)))

private lemma cert098P1_021_valid :
    checkCsCertBary 98 100 20000 6 16 7 2435 2502 cert098P1_021 = true := by
  decide

private def cert098P1_022 : CsCertBary :=
  .rad 2536 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P1_022_valid :
    checkCsCertBary 98 100 20000 7 32 14 2502 2570 cert098P1_022 = true := by
  decide

private def cert098P1_023 : CsCertBary :=
  .rad 2536 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 9))

private lemma cert098P1_023_valid :
    checkCsCertBary 98 100 20000 7 33 14 2502 2570 cert098P1_023 = true := by
  decide

private def cert098P1_024 : CsCertBary :=
  .rad 2536 (.spc (.leaf 9) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P1_024_valid :
    checkCsCertBary 98 100 20000 7 32 15 2502 2570 cert098P1_024 = true := by
  decide

private def cert098P1_025 : CsCertBary :=
  .rad 2638 (.spc (.leaf 9) (.leaf 9) (.rad 2604 (.leaf 10) (.leaf 10))) (.spc (.leaf 9) (.leaf
  10) (.rad 2672 (.leaf 10) (.spc (.leaf 8) (.leaf 8) (.leaf 9))))

private lemma cert098P1_025_valid :
    checkCsCertBary 98 100 20000 6 16 6 2570 2706 cert098P1_025 = true := by
  decide

private def cert098P1_026 : CsCertBary :=
  .rad 2638 (.spc (.leaf 9) (.leaf 8) (.rad 2604 (.leaf 9) (.leaf 9))) (.spc (.leaf 9) (.leaf 9)
  (.rad 2672 (.leaf 9) (.leaf 9)))

private lemma cert098P1_026_valid :
    checkCsCertBary 98 100 20000 6 17 6 2570 2706 cert098P1_026 = true := by
  decide

private def cert098P1_027 : CsCertBary :=
  .rad 2604 (.spc (.leaf 8) (.leaf 9) (.leaf 10)) (.spc (.leaf 9) (.leaf 9) (.leaf 10))

private lemma cert098P1_027_valid :
    checkCsCertBary 98 100 20000 7 32 14 2570 2638 cert098P1_027 = true := by
  decide

private def cert098P1_028 : CsCertBary :=
  .rad 2604 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))

private lemma cert098P1_028_valid :
    checkCsCertBary 98 100 20000 7 33 14 2570 2638 cert098P1_028 = true := by
  decide

private def cert098P1_029 : CsCertBary :=
  .rad 2604 (.spc (.leaf 10) (.leaf 9) (.rad 2587 (.leaf 9) (.leaf 9))) (.spc (.leaf 10) (.leaf 9)
  (.leaf 10))

private lemma cert098P1_029_valid :
    checkCsCertBary 98 100 20000 7 32 15 2570 2638 cert098P1_029 = true := by
  decide

private def cert098P1_030 : CsCertBary :=
  .rad 2672 (.spc (.leaf 10) (.leaf 10) (.rad 2655 (.leaf 9) (.leaf 9))) (.spc (.leaf 10) (.leaf
  10) (.rad 2689 (.leaf 9) (.leaf 10)))

private lemma cert098P1_030_valid :
    checkCsCertBary 98 100 20000 7 32 14 2638 2706 cert098P1_030 = true := by
  decide

private def cert098P1_031 : CsCertBary :=
  .rad 2672 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))

private lemma cert098P1_031_valid :
    checkCsCertBary 98 100 20000 7 33 14 2638 2706 cert098P1_031 = true := by
  decide

private def cert098P1_032 : CsCertBary :=
  .rad 2672 (.spc (.rad 2655 (.leaf 9) (.leaf 9)) (.leaf 10) (.leaf 10)) (.spc (.rad 2689 (.leaf
  10) (.leaf 10)) (.leaf 10) (.rad 2689 (.leaf 9) (.leaf 9)))

private lemma cert098P1_032_valid :
    checkCsCertBary 98 100 20000 7 32 15 2638 2706 cert098P1_032 = true := by
  decide

private def cert098P1_033 : CsCertBary :=
  .rad 2300 (.spc (.leaf 7) (.leaf 7) (.rad 2232 (.leaf 8) (.leaf 7))) (.spc (.leaf 6) (.leaf 6)
  (.leaf 8))

private lemma cert098P1_033_valid :
    checkCsCertBary 98 100 20000 5 12 0 2165 2435 cert098P1_033 = true := by
  decide

private def cert098P1_034 : CsCertBary :=
  .rad 2300 (.leaf 8) (.leaf 8)

private lemma cert098P1_034_valid :
    checkCsCertBary 98 100 20000 5 13 0 2165 2435 cert098P1_034 = true := by
  decide

private def cert098P1_035 : CsCertBary :=
  .rad 2300 (.spc (.rad 2232 (.spc (.leaf 8) (.leaf 7) (.leaf 9)) (.spc (.leaf 7) (.leaf 7) (.leaf
  8))) (.leaf 10) (.rad 2232 (.spc (.leaf 10) (.leaf 8) (.rad 2198 (.leaf 9) (.leaf 9))) (.spc
  (.leaf 9) (.leaf 8) (.leaf 10)))) (.spc (.rad 2367 (.leaf 9) (.leaf 8)) (.rad 2367 (.leaf 8)
  (.leaf 8)) (.rad 2367 (.spc (.leaf 8) (.leaf 8) (.leaf 10)) (.spc (.leaf 8) (.leaf 7) (.leaf
  8))))

private lemma cert098P1_035_valid :
    checkCsCertBary 98 100 20000 5 12 1 2165 2435 cert098P1_035 = true := by
  decide

private def cert098P1_036 : CsCertBary :=
  .spc (.rad 2570 (.leaf 7) (.leaf 6)) (.rad 2570 (.leaf 8) (.leaf 7)) (.rad 2570 (.spc (.leaf 9)
  (.leaf 9) (.rad 2502 (.leaf 10) (.leaf 9))) (.spc (.leaf 6) (.leaf 8) (.leaf 9)))

private lemma cert098P1_036_valid :
    checkCsCertBary 98 100 20000 4 6 0 2435 2706 cert098P1_036 = true := by
  decide

private def cert098P1_037 : CsCertBary :=
  .rad 2435 (.spc (.leaf 10) (.leaf 7) (.rad 2300 (.spc (.leaf 7) (.leaf 6) (.leaf 7)) (.spc
  (.leaf 7) (.leaf 6) (.leaf 7)))) (.spc (.leaf 9) (.leaf 6) (.rad 2570 (.leaf 9) (.leaf 7)))

private lemma cert098P1_037_valid :
    checkCsCertBary 98 100 20000 4 7 0 2165 2706 cert098P1_037 = true := by
  decide

private def cert098P1_038 : CsCertBary :=
  .rad 2232 (.spc (.rad 2198 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 2198 (.leaf 10) (.leaf 10)))
  (.spc (.rad 2266 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 2266 (.leaf 9) (.leaf 9)))

private lemma cert098P1_038_valid :
    checkCsCertBary 98 100 20000 6 24 4 2165 2300 cert098P1_038 = true := by
  decide

private def cert098P1_039 : CsCertBary :=
  .rad 2232 (.leaf 10) (.spc (.leaf 8) (.leaf 7) (.leaf 8))

private lemma cert098P1_039_valid :
    checkCsCertBary 98 100 20000 6 25 4 2165 2300 cert098P1_039 = true := by
  decide

private def cert098P1_040 : CsCertBary :=
  .rad 2232 (.spc (.rad 2198 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf
  8))) (.leaf 10) (.rad 2198 (.leaf 10) (.leaf 10))) (.spc (.rad 2266 (.leaf 10) (.leaf 9)) (.rad
  2266 (.leaf 9) (.leaf 8)) (.rad 2266 (.leaf 9) (.leaf 9)))

private lemma cert098P1_040_valid :
    checkCsCertBary 98 100 20000 6 24 5 2165 2300 cert098P1_040 = true := by
  decide

private def cert098P1_041 : CsCertBary :=
  .spc (.rad 2367 (.spc (.rad 2333 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 2333 (.leaf 9) (.leaf 9)))
  (.spc (.leaf 10) (.leaf 9) (.leaf 10))) (.rad 2367 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc
  (.leaf 8) (.leaf 7) (.leaf 8))) (.rad 2367 (.spc (.leaf 10) (.leaf 9) (.rad 2333 (.leaf 9)
  (.leaf 9))) (.spc (.leaf 9) (.leaf 9) (.leaf 9)))

private lemma cert098P1_041_valid :
    checkCsCertBary 98 100 20000 5 12 2 2300 2435 cert098P1_041 = true := by
  decide

private def cert098P1_042 : CsCertBary :=
  .rad 2300 (.spc (.leaf 10) (.leaf 8) (.rad 2232 (.leaf 8) (.leaf 8))) (.spc (.leaf 10) (.leaf 8)
  (.rad 2367 (.leaf 8) (.leaf 8)))

private lemma cert098P1_042_valid :
    checkCsCertBary 98 100 20000 5 13 2 2165 2435 cert098P1_042 = true := by
  decide

private def cert098P1_043 : CsCertBary :=
  .spc (.rad 2232 (.spc (.rad 2198 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 10)) (.spc (.rad 2266
  (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 10))) (.rad 2232 (.leaf 9) (.spc (.leaf 8) (.leaf 7)
  (.leaf 8))) (.rad 2232 (.spc (.leaf 8) (.leaf 8) (.leaf 7)) (.spc (.leaf 9) (.leaf 8) (.leaf
  8)))

private lemma cert098P1_043_valid :
    checkCsCertBary 98 100 20000 5 12 3 2165 2300 cert098P1_043 = true := by
  decide

private def cert098P1_044 : CsCertBary :=
  .spc (.rad 2367 (.spc (.rad 2333 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 9)) (.spc (.leaf 10)
  (.leaf 9) (.leaf 9))) (.rad 2367 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc (.leaf 9) (.leaf 8)
  (.leaf 8))) (.rad 2367 (.spc (.leaf 9) (.leaf 8) (.leaf 7)) (.spc (.leaf 8) (.leaf 8) (.leaf
  8)))

private lemma cert098P1_044_valid :
    checkCsCertBary 98 100 20000 5 12 3 2300 2435 cert098P1_044 = true := by
  decide

private def cert098P1_045 : CsCertBary :=
  .rad 2570 (.spc (.rad 2502 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 7) (.leaf 8) (.leaf
  8))) (.rad 2502 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.leaf 9)) (.rad 2502 (.spc (.leaf 9)
  (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8)))) (.spc (.rad 2638 (.leaf 9) (.leaf
  7)) (.rad 2638 (.leaf 9) (.leaf 8)) (.rad 2638 (.spc (.leaf 7) (.leaf 7) (.leaf 7)) (.leaf 8)))

private lemma cert098P1_045_valid :
    checkCsCertBary 98 100 20000 5 12 2 2435 2706 cert098P1_045 = true := by
  decide

private def cert098P1_046 : CsCertBary :=
  .rad 2570 (.spc (.rad 2502 (.leaf 8) (.leaf 8)) (.leaf 8) (.rad 2502 (.leaf 8) (.leaf 9))) (.spc
  (.rad 2638 (.leaf 8) (.leaf 8)) (.leaf 8) (.rad 2638 (.leaf 10) (.leaf 10)))

private lemma cert098P1_046_valid :
    checkCsCertBary 98 100 20000 5 13 2 2435 2706 cert098P1_046 = true := by
  decide

private def cert098P1_047 : CsCertBary :=
  .rad 2570 (.spc (.rad 2502 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 7) (.leaf 8) (.leaf
  8))) (.rad 2502 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))) (.rad
  2502 (.leaf 10) (.leaf 10))) (.spc (.rad 2638 (.leaf 8) (.leaf 8)) (.rad 2638 (.spc (.leaf 7)
  (.leaf 7) (.leaf 8)) (.leaf 9)) (.rad 2638 (.leaf 9) (.leaf 8)))

private lemma cert098P1_047_valid :
    checkCsCertBary 98 100 20000 5 12 3 2435 2706 cert098P1_047 = true := by
  decide

private def cert098P1_048 : CsCertBary :=
  .rad 2977 (.spc (.leaf 7) (.leaf 9) (.rad 2841 (.leaf 8) (.leaf 7))) (.spc (.leaf 6) (.leaf 6)
  (.leaf 7))

private lemma cert098P1_048_valid :
    checkCsCertBary 98 100 20000 4 6 0 2706 3248 cert098P1_048 = true := by
  decide

private def cert098P1_049 : CsCertBary :=
  .rad 2977 (.spc (.leaf 8) (.leaf 5) (.rad 2841 (.leaf 7) (.leaf 8))) (.spc (.leaf 7) (.leaf 6)
  (.rad 3112 (.leaf 7) (.leaf 7)))

private lemma cert098P1_049_valid :
    checkCsCertBary 98 100 20000 4 7 0 2706 3248 cert098P1_049 = true := by
  decide

private def cert098P1_050 : CsCertBary :=
  .rad 2977 (.spc (.rad 2841 (.spc (.leaf 7) (.leaf 10) (.leaf 9)) (.spc (.leaf 6) (.leaf 7)
  (.leaf 7))) (.rad 2841 (.spc (.rad 2773 (.leaf 7) (.leaf 8)) (.leaf 8) (.rad 2773 (.leaf 9)
  (.leaf 8))) (.spc (.leaf 8) (.leaf 7) (.leaf 8))) (.rad 2841 (.spc (.leaf 9) (.rad 2773 (.leaf
  8) (.leaf 8)) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8)))) (.spc (.rad 3112 (.leaf 7)
  (.leaf 7)) (.rad 3112 (.spc (.leaf 6) (.leaf 7) (.leaf 7)) (.leaf 7)) (.rad 3112 (.spc (.leaf 6)
  (.leaf 7) (.leaf 7)) (.spc (.leaf 7) (.leaf 7) (.leaf 7))))

private lemma cert098P1_050_valid :
    checkCsCertBary 98 100 20000 4 6 1 2706 3248 cert098P1_050 = true := by
  decide

/-- Certified $0.98$ lower bound on cylinder `(L=3, a=2, b=0)` and
radius interval `[2165/20000, 2706/20000]`. -/
theorem csBound098_3_2_0_left : CsBoundBary 98 100 20000 3 2 0 2165 2706 :=
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_000_valid) (csBary_rad 2435
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_001_valid) (csBary_leaf (by decide)
  (by decide) cert098P1_002_valid) (csBary_leaf (by decide) (by decide) cert098P1_003_valid))
  (csBary_leaf (by decide) (by decide) cert098P1_004_valid)) (csBary_rad 2435 (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P1_005_valid) (csBary_rad 2300 (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P1_006_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_007_valid) (csBary_leaf (by decide) (by decide) cert098P1_008_valid)) (csBary_leaf (by
  decide) (by decide) cert098P1_009_valid)) (csBary_rad 2300 (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P1_010_valid) (csBary_leaf (by decide) (by decide) cert098P1_011_valid)
  (csBary_leaf (by decide) (by decide) cert098P1_012_valid)) (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P1_013_valid) (csBary_leaf (by decide) (by decide) cert098P1_014_valid)
  (csBary_rad 2367 (csBary_leaf (by decide) (by decide) cert098P1_015_valid) (csBary_leaf (by
  decide) (by decide) cert098P1_016_valid))))) (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P1_017_valid) (csBary_leaf (by decide) (by decide) cert098P1_018_valid) (csBary_rad 2570
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_019_valid) (csBary_leaf (by decide)
  (by decide) cert098P1_020_valid) (csBary_rad 2502 (csBary_leaf (by decide) (by decide)
  cert098P1_021_valid) (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_022_valid)
  (csBary_leaf (by decide) (by decide) cert098P1_023_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_024_valid)))) (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_025_valid)
  (csBary_leaf (by decide) (by decide) cert098P1_026_valid) (csBary_rad 2638 (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P1_027_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_028_valid) (csBary_leaf (by decide) (by decide) cert098P1_029_valid)) (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P1_030_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_031_valid) (csBary_leaf (by decide) (by decide) cert098P1_032_valid))))))))

/-- Certified $0.98$ lower bound on cylinder `(L=3, a=3, b=0)` and
radius interval `[2165/20000, 3248/20000]`. -/
theorem csBound098_3_3_0 : CsBoundBary 98 100 20000 3 3 0 2165 3248 :=
  (csBary_rad 2706 (csBary_spc (csBary_rad 2435 (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P1_033_valid) (csBary_leaf (by decide) (by decide) cert098P1_034_valid) (csBary_leaf (by
  decide) (by decide) cert098P1_035_valid)) (csBary_leaf (by decide) (by decide)
  cert098P1_036_valid)) (csBary_leaf (by decide) (by decide) cert098P1_037_valid) (csBary_rad 2435
  (csBary_spc (csBary_rad 2300 (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P1_038_valid) (csBary_leaf (by decide) (by decide) cert098P1_039_valid) (csBary_leaf (by
  decide) (by decide) cert098P1_040_valid)) (csBary_leaf (by decide) (by decide)
  cert098P1_041_valid)) (csBary_leaf (by decide) (by decide) cert098P1_042_valid) (csBary_rad 2300
  (csBary_leaf (by decide) (by decide) cert098P1_043_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_044_valid))) (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_045_valid)
  (csBary_leaf (by decide) (by decide) cert098P1_046_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_047_valid)))) (csBary_spc (csBary_leaf (by decide) (by decide) cert098P1_048_valid)
  (csBary_leaf (by decide) (by decide) cert098P1_049_valid) (csBary_leaf (by decide) (by decide)
  cert098P1_050_valid)))

end Papers.arxiv_2301_08298
