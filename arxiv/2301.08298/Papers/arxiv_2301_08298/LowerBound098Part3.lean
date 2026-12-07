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
# Unconditional $0.98 \le C^s(S)$ Certified Branch-and-Bound Cover (Part 3 of 5)
-/

public section

namespace Papers.arxiv_2301_08298

private def cert098P3_000 : CsCertBary :=
  .rad 2232 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 9) (.leaf 8))

private lemma cert098P3_000_valid :
    checkCsCertBary 98 100 20000 6 16 8 2165 2300 cert098P3_000 = true := by
  decide

private def cert098P3_001 : CsCertBary :=
  .rad 2232 (.spc (.leaf 10) (.rad 2198 (.leaf 9) (.leaf 9)) (.leaf 9)) (.spc (.leaf 10) (.rad
  2266 (.leaf 9) (.leaf 9)) (.leaf 9))

private lemma cert098P3_001_valid :
    checkCsCertBary 98 100 20000 6 17 8 2165 2300 cert098P3_001 = true := by
  decide

private def cert098P3_002 : CsCertBary :=
  .rad 2232 (.leaf 9) (.spc (.leaf 8) (.leaf 8) (.leaf 7))

private lemma cert098P3_002_valid :
    checkCsCertBary 98 100 20000 6 16 9 2165 2300 cert098P3_002 = true := by
  decide

private def cert098P3_003 : CsCertBary :=
  .spc (.rad 2333 (.leaf 9) (.leaf 10)) (.leaf 10) (.leaf 9)

private lemma cert098P3_003_valid :
    checkCsCertBary 98 100 20000 6 16 8 2300 2367 cert098P3_003 = true := by
  decide

private def cert098P3_004 : CsCertBary :=
  .spc (.rad 2401 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))) (.rad
  2401 (.leaf 9) (.leaf 9)) (.rad 2401 (.leaf 8) (.leaf 9))

private lemma cert098P3_004_valid :
    checkCsCertBary 98 100 20000 6 16 8 2367 2435 cert098P3_004 = true := by
  decide

private def cert098P3_005 : CsCertBary :=
  .rad 2367 (.spc (.leaf 9) (.rad 2333 (.leaf 9) (.leaf 9)) (.leaf 9)) (.spc (.leaf 10) (.leaf 10)
  (.leaf 9))

private lemma cert098P3_005_valid :
    checkCsCertBary 98 100 20000 6 17 8 2300 2435 cert098P3_005 = true := by
  decide

private def cert098P3_006 : CsCertBary :=
  .rad 2367 (.spc (.leaf 8) (.leaf 8) (.leaf 7)) (.spc (.leaf 9) (.leaf 9) (.leaf 8))

private lemma cert098P3_006_valid :
    checkCsCertBary 98 100 20000 6 16 9 2300 2435 cert098P3_006 = true := by
  decide

private def cert098P3_007 : CsCertBary :=
  .rad 2232 (.spc (.rad 2198 (.leaf 10) (.leaf 10)) (.rad 2198 (.spc (.leaf 8) (.leaf 8) (.leaf
  8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))) (.leaf 10)) (.spc (.rad 2266 (.leaf 9) (.leaf 9))
  (.rad 2266 (.leaf 10) (.leaf 9)) (.rad 2266 (.leaf 9) (.leaf 8)))

private lemma cert098P3_007_valid :
    checkCsCertBary 98 100 20000 6 18 8 2165 2300 cert098P3_007 = true := by
  decide

private def cert098P3_008 : CsCertBary :=
  .rad 2232 (.spc (.rad 2198 (.leaf 10) (.leaf 10)) (.rad 2198 (.leaf 9) (.leaf 9)) (.leaf 9))
  (.spc (.rad 2266 (.leaf 9) (.leaf 9)) (.rad 2266 (.leaf 9) (.leaf 9)) (.leaf 9))

private lemma cert098P3_008_valid :
    checkCsCertBary 98 100 20000 6 19 8 2165 2300 cert098P3_008 = true := by
  decide

private def cert098P3_009 : CsCertBary :=
  .rad 2232 (.leaf 10) (.spc (.leaf 8) (.leaf 8) (.leaf 7))

private lemma cert098P3_009_valid :
    checkCsCertBary 98 100 20000 6 18 9 2165 2300 cert098P3_009 = true := by
  decide

private def cert098P3_010 : CsCertBary :=
  .spc (.rad 2367 (.spc (.rad 2333 (.leaf 9) (.leaf 9)) (.leaf 10) (.leaf 9)) (.spc (.leaf 9)
  (.leaf 9) (.leaf 9))) (.rad 2367 (.spc (.rad 2333 (.leaf 9) (.leaf 9)) (.rad 2333 (.leaf 9)
  (.leaf 9)) (.leaf 9)) (.spc (.leaf 10) (.leaf 10) (.leaf 9))) (.rad 2367 (.spc (.leaf 8) (.leaf
  8) (.leaf 7)) (.spc (.leaf 8) (.leaf 8) (.leaf 7)))

private lemma cert098P3_010_valid :
    checkCsCertBary 98 100 20000 5 9 4 2300 2435 cert098P3_010 = true := by
  decide

private def cert098P3_011 : CsCertBary :=
  .rad 2300 (.spc (.rad 2232 (.leaf 8) (.leaf 8)) (.leaf 10) (.leaf 8)) (.spc (.rad 2367 (.leaf 8)
  (.leaf 8)) (.leaf 10) (.leaf 8))

private lemma cert098P3_011_valid :
    checkCsCertBary 98 100 20000 5 8 5 2165 2435 cert098P3_011 = true := by
  decide

private def cert098P3_012 : CsCertBary :=
  .spc (.rad 2468 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))) (.rad
  2468 (.leaf 10) (.leaf 10)) (.rad 2468 (.leaf 10) (.leaf 10))

private lemma cert098P3_012_valid :
    checkCsCertBary 98 100 20000 6 16 8 2435 2502 cert098P3_012 = true := by
  decide

private def cert098P3_013 : CsCertBary :=
  .rad 2536 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P3_013_valid :
    checkCsCertBary 98 100 20000 7 32 16 2502 2570 cert098P3_013 = true := by
  decide

private def cert098P3_014 : CsCertBary :=
  .rad 2536 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))

private lemma cert098P3_014_valid :
    checkCsCertBary 98 100 20000 7 33 16 2502 2570 cert098P3_014 = true := by
  decide

private def cert098P3_015 : CsCertBary :=
  .rad 2536 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P3_015_valid :
    checkCsCertBary 98 100 20000 7 32 17 2502 2570 cert098P3_015 = true := by
  decide

private def cert098P3_016 : CsCertBary :=
  .rad 2502 (.spc (.leaf 10) (.leaf 8) (.leaf 8)) (.spc (.rad 2536 (.leaf 8) (.leaf 9)) (.leaf 8)
  (.leaf 9))

private lemma cert098P3_016_valid :
    checkCsCertBary 98 100 20000 6 17 8 2435 2570 cert098P3_016 = true := by
  decide

private def cert098P3_017 : CsCertBary :=
  .rad 2502 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.rad 2536 (.leaf 8) (.leaf 9)) (.leaf 9)
  (.leaf 8))

private lemma cert098P3_017_valid :
    checkCsCertBary 98 100 20000 6 16 9 2435 2570 cert098P3_017 = true := by
  decide

private def cert098P3_018 : CsCertBary :=
  .rad 2604 (.spc (.rad 2587 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9)
  (.leaf 10))

private lemma cert098P3_018_valid :
    checkCsCertBary 98 100 20000 7 32 16 2570 2638 cert098P3_018 = true := by
  decide

private def cert098P3_019 : CsCertBary :=
  .rad 2604 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))

private lemma cert098P3_019_valid :
    checkCsCertBary 98 100 20000 7 33 16 2570 2638 cert098P3_019 = true := by
  decide

private def cert098P3_020 : CsCertBary :=
  .rad 2604 (.spc (.leaf 10) (.leaf 9) (.leaf 8)) (.spc (.leaf 10) (.leaf 9) (.leaf 9))

private lemma cert098P3_020_valid :
    checkCsCertBary 98 100 20000 7 32 17 2570 2638 cert098P3_020 = true := by
  decide

private def cert098P3_021 : CsCertBary :=
  .rad 2672 (.spc (.leaf 10) (.leaf 10) (.rad 2655 (.leaf 9) (.leaf 9))) (.spc (.rad 2689 (.leaf
  9) (.leaf 9)) (.leaf 10) (.rad 2689 (.leaf 10) (.leaf 10)))

private lemma cert098P3_021_valid :
    checkCsCertBary 98 100 20000 7 32 16 2638 2706 cert098P3_021 = true := by
  decide

private def cert098P3_022 : CsCertBary :=
  .rad 2672 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))

private lemma cert098P3_022_valid :
    checkCsCertBary 98 100 20000 7 33 16 2638 2706 cert098P3_022 = true := by
  decide

private def cert098P3_023 : CsCertBary :=
  .rad 2672 (.spc (.rad 2655 (.leaf 9) (.leaf 9)) (.leaf 10) (.leaf 10)) (.spc (.rad 2689 (.leaf
  9) (.leaf 10)) (.leaf 10) (.leaf 10))

private lemma cert098P3_023_valid :
    checkCsCertBary 98 100 20000 7 32 17 2638 2706 cert098P3_023 = true := by
  decide

private def cert098P3_024 : CsCertBary :=
  .rad 2638 (.spc (.rad 2604 (.leaf 9) (.leaf 9)) (.leaf 8) (.leaf 9)) (.spc (.rad 2672 (.leaf 9)
  (.leaf 9)) (.leaf 9) (.leaf 9))

private lemma cert098P3_024_valid :
    checkCsCertBary 98 100 20000 6 17 8 2570 2706 cert098P3_024 = true := by
  decide

private def cert098P3_025 : CsCertBary :=
  .rad 2638 (.spc (.rad 2604 (.leaf 10) (.leaf 10)) (.leaf 9) (.leaf 9)) (.spc (.rad 2672 (.leaf
  10) (.spc (.leaf 9) (.leaf 8) (.leaf 8))) (.leaf 10) (.leaf 9))

private lemma cert098P3_025_valid :
    checkCsCertBary 98 100 20000 6 16 9 2570 2706 cert098P3_025 = true := by
  decide

private def cert098P3_026 : CsCertBary :=
  .rad 2570 (.spc (.rad 2502 (.spc (.leaf 8) (.leaf 9) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf
  8))) (.rad 2502 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))) (.rad
  2502 (.spc (.leaf 8) (.leaf 8) (.leaf 7)) (.leaf 9))) (.spc (.rad 2638 (.spc (.leaf 7) (.leaf 7)
  (.leaf 7)) (.leaf 9)) (.rad 2638 (.leaf 9) (.leaf 7)) (.rad 2638 (.leaf 9) (.leaf 8)))

private lemma cert098P3_026_valid :
    checkCsCertBary 98 100 20000 5 9 4 2435 2706 cert098P3_026 = true := by
  decide

private def cert098P3_027 : CsCertBary :=
  .rad 2570 (.spc (.rad 2502 (.leaf 8) (.leaf 9)) (.rad 2502 (.leaf 8) (.leaf 8)) (.leaf 8)) (.spc
  (.rad 2638 (.leaf 10) (.leaf 10)) (.rad 2638 (.leaf 8) (.leaf 8)) (.leaf 8))

private lemma cert098P3_027_valid :
    checkCsCertBary 98 100 20000 5 8 5 2435 2706 cert098P3_027 = true := by
  decide

private def cert098P3_028 : CsCertBary :=
  .rad 2300 (.spc (.rad 2232 (.spc (.rad 2198 (.leaf 9) (.leaf 9)) (.leaf 10) (.leaf 8)) (.spc
  (.leaf 10) (.leaf 9) (.leaf 8))) (.rad 2232 (.spc (.leaf 9) (.leaf 8) (.leaf 7)) (.spc (.leaf 8)
  (.leaf 7) (.leaf 7))) (.leaf 10)) (.spc (.rad 2367 (.spc (.leaf 10) (.leaf 8) (.leaf 8)) (.spc
  (.leaf 8) (.leaf 8) (.leaf 7))) (.rad 2367 (.leaf 9) (.leaf 8)) (.rad 2367 (.leaf 8) (.leaf 8)))

private lemma cert098P3_028_valid :
    checkCsCertBary 98 100 20000 5 10 4 2165 2435 cert098P3_028 = true := by
  decide

private def cert098P3_029 : CsCertBary :=
  .rad 2300 (.spc (.rad 2232 (.leaf 8) (.leaf 7)) (.rad 2232 (.leaf 8) (.leaf 8)) (.leaf 7)) (.spc
  (.leaf 9) (.leaf 10) (.leaf 7))

private lemma cert098P3_029_valid :
    checkCsCertBary 98 100 20000 5 11 4 2165 2435 cert098P3_029 = true := by
  decide

private def cert098P3_030 : CsCertBary :=
  .rad 2300 (.leaf 8) (.leaf 8)

private lemma cert098P3_030_valid :
    checkCsCertBary 98 100 20000 5 10 5 2165 2435 cert098P3_030 = true := by
  decide

private def cert098P3_031 : CsCertBary :=
  .spc (.rad 2570 (.spc (.rad 2502 (.leaf 10) (.leaf 9)) (.leaf 9) (.leaf 9)) (.spc (.leaf 9)
  (.leaf 8) (.leaf 8))) (.rad 2570 (.spc (.leaf 8) (.rad 2502 (.leaf 8) (.leaf 8)) (.leaf 7))
  (.spc (.leaf 8) (.leaf 9) (.leaf 8))) (.rad 2570 (.leaf 8) (.leaf 8))

private lemma cert098P3_031_valid :
    checkCsCertBary 98 100 20000 4 5 2 2435 2706 cert098P3_031 = true := by
  decide

private def cert098P3_032 : CsCertBary :=
  .rad 2435 (.spc (.rad 2300 (.spc (.leaf 7) (.leaf 7) (.leaf 6)) (.spc (.leaf 7) (.leaf 7) (.leaf
  6))) (.leaf 10) (.leaf 7)) (.spc (.rad 2570 (.leaf 9) (.leaf 7)) (.leaf 9) (.leaf 6))

private lemma cert098P3_032_valid :
    checkCsCertBary 98 100 20000 4 4 3 2165 2706 cert098P3_032 = true := by
  decide

/-- Certified $0.98$ lower bound on cylinder `(L=3, a=2, b=1)` and
radius interval `[2165/20000, 2706/20000]`. -/
theorem csBound098_3_2_1_left : CsBoundBary 98 100 20000 3 2 1 2165 2706 :=
  (csBary_spc (csBary_rad 2435 (csBary_spc (csBary_rad 2300 (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P3_000_valid) (csBary_leaf (by decide) (by decide) cert098P3_001_valid)
  (csBary_leaf (by decide) (by decide) cert098P3_002_valid)) (csBary_spc (csBary_rad 2367
  (csBary_leaf (by decide) (by decide) cert098P3_003_valid) (csBary_leaf (by decide) (by decide)
  cert098P3_004_valid)) (csBary_leaf (by decide) (by decide) cert098P3_005_valid) (csBary_leaf (by
  decide) (by decide) cert098P3_006_valid))) (csBary_rad 2300 (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P3_007_valid) (csBary_leaf (by decide) (by decide) cert098P3_008_valid)
  (csBary_leaf (by decide) (by decide) cert098P3_009_valid)) (csBary_leaf (by decide) (by decide)
  cert098P3_010_valid)) (csBary_leaf (by decide) (by decide) cert098P3_011_valid)) (csBary_spc
  (csBary_rad 2570 (csBary_spc (csBary_rad 2502 (csBary_leaf (by decide) (by decide)
  cert098P3_012_valid) (csBary_spc (csBary_leaf (by decide) (by decide) cert098P3_013_valid)
  (csBary_leaf (by decide) (by decide) cert098P3_014_valid) (csBary_leaf (by decide) (by decide)
  cert098P3_015_valid))) (csBary_leaf (by decide) (by decide) cert098P3_016_valid) (csBary_leaf
  (by decide) (by decide) cert098P3_017_valid)) (csBary_spc (csBary_rad 2638 (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P3_018_valid) (csBary_leaf (by decide) (by decide)
  cert098P3_019_valid) (csBary_leaf (by decide) (by decide) cert098P3_020_valid)) (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P3_021_valid) (csBary_leaf (by decide) (by decide)
  cert098P3_022_valid) (csBary_leaf (by decide) (by decide) cert098P3_023_valid))) (csBary_leaf
  (by decide) (by decide) cert098P3_024_valid) (csBary_leaf (by decide) (by decide)
  cert098P3_025_valid))) (csBary_leaf (by decide) (by decide) cert098P3_026_valid) (csBary_leaf
  (by decide) (by decide) cert098P3_027_valid))) (csBary_rad 2435 (csBary_spc (csBary_leaf (by
  decide) (by decide) cert098P3_028_valid) (csBary_leaf (by decide) (by decide)
  cert098P3_029_valid) (csBary_leaf (by decide) (by decide) cert098P3_030_valid)) (csBary_leaf (by
  decide) (by decide) cert098P3_031_valid)) (csBary_leaf (by decide) (by decide)
  cert098P3_032_valid))

end Papers.arxiv_2301_08298
