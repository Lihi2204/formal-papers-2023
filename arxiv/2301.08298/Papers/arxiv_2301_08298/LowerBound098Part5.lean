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
# Unconditional $0.98 \le C^s(S)$ Certified Branch-and-Bound Cover (Part 5 of 5)
-/

public section

namespace Papers.arxiv_2301_08298

private def cert098P5_000 : CsCertBary :=
  .rad 3518 (.spc (.leaf 6) (.leaf 5) (.rad 3383 (.leaf 8) (.leaf 8))) (.spc (.leaf 6) (.leaf 6)
  (.rad 3653 (.leaf 9) (.leaf 9)))

private lemma cert098P5_000_valid :
    checkCsCertBary 98 100 20000 4 4 0 3248 3789 cert098P5_000 = true := by
  decide

private def cert098P5_001 : CsCertBary :=
  .rad 3518 (.spc (.leaf 5) (.leaf 5) (.leaf 7)) (.leaf 8)

private lemma cert098P5_001_valid :
    checkCsCertBary 98 100 20000 4 5 0 3248 3789 cert098P5_001 = true := by
  decide

private def cert098P5_002 : CsCertBary :=
  .rad 3383 (.spc (.leaf 9) (.leaf 9) (.rad 3315 (.spc (.leaf 8) (.leaf 8) (.leaf 10)) (.spc
  (.leaf 8) (.leaf 7) (.leaf 9)))) (.spc (.leaf 9) (.leaf 7) (.rad 3450 (.spc (.leaf 7) (.leaf 7)
  (.leaf 8)) (.leaf 9)))

private lemma cert098P5_002_valid :
    checkCsCertBary 98 100 20000 5 8 2 3248 3518 cert098P5_002 = true := by
  decide

private def cert098P5_003 : CsCertBary :=
  .rad 3383 (.spc (.leaf 6) (.leaf 6) (.leaf 8)) (.leaf 9)

private lemma cert098P5_003_valid :
    checkCsCertBary 98 100 20000 5 9 2 3248 3518 cert098P5_003 = true := by
  decide

private def cert098P5_004 : CsCertBary :=
  .spc (.rad 3281 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 9)))
  (.leaf 10) (.rad 3281 (.spc (.leaf 9) (.leaf 9) (.leaf 10)) (.spc (.leaf 9) (.leaf 8) (.leaf
  10)))

private lemma cert098P5_004_valid :
    checkCsCertBary 98 100 20000 6 16 6 3248 3315 cert098P5_004 = true := by
  decide

private def cert098P5_005 : CsCertBary :=
  .spc (.rad 3349 (.leaf 10) (.leaf 9)) (.leaf 9) (.rad 3349 (.spc (.leaf 8) (.leaf 8) (.leaf 9))
  (.spc (.leaf 9) (.leaf 8) (.leaf 9)))

private lemma cert098P5_005_valid :
    checkCsCertBary 98 100 20000 6 16 6 3315 3383 cert098P5_005 = true := by
  decide

private def cert098P5_006 : CsCertBary :=
  .rad 3315 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))

private lemma cert098P5_006_valid :
    checkCsCertBary 98 100 20000 6 17 6 3248 3383 cert098P5_006 = true := by
  decide

private def cert098P5_007 : CsCertBary :=
  .rad 3281 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P5_007_valid :
    checkCsCertBary 98 100 20000 7 32 14 3248 3315 cert098P5_007 = true := by
  decide

private def cert098P5_008 : CsCertBary :=
  .rad 3281 (.leaf 9) (.leaf 9)

private lemma cert098P5_008_valid :
    checkCsCertBary 98 100 20000 7 33 14 3248 3315 cert098P5_008 = true := by
  decide

private def cert098P5_009 : CsCertBary :=
  .rad 3281 (.spc (.leaf 10) (.leaf 8) (.rad 3264 (.leaf 9) (.leaf 10))) (.spc (.leaf 10) (.leaf
  9) (.rad 3298 (.leaf 10) (.leaf 10)))

private lemma cert098P5_009_valid :
    checkCsCertBary 98 100 20000 7 32 15 3248 3315 cert098P5_009 = true := by
  decide

private def cert098P5_010 : CsCertBary :=
  .rad 3349 (.spc (.leaf 10) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 10))

private lemma cert098P5_010_valid :
    checkCsCertBary 98 100 20000 7 32 14 3315 3383 cert098P5_010 = true := by
  decide

private def cert098P5_011 : CsCertBary :=
  .leaf 10

private lemma cert098P5_011_valid :
    checkCsCertBary 98 100 20000 7 33 14 3315 3383 cert098P5_011 = true := by
  decide

private def cert098P5_012 : CsCertBary :=
  .spc (.rad 3332 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 3332 (.leaf 10) (.spc (.leaf 9) (.leaf 9)
  (.leaf 9)))

private lemma cert098P5_012_valid :
    checkCsCertBary 98 100 20000 7 32 15 3315 3349 cert098P5_012 = true := by
  decide

private def cert098P5_013 : CsCertBary :=
  .spc (.rad 3366 (.leaf 10) (.leaf 10)) (.leaf 9) (.rad 3366 (.spc (.leaf 9) (.leaf 9) (.leaf 9))
  (.spc (.leaf 9) (.leaf 9) (.leaf 10)))

private lemma cert098P5_013_valid :
    checkCsCertBary 98 100 20000 7 32 15 3349 3383 cert098P5_013 = true := by
  decide

private def cert098P5_014 : CsCertBary :=
  .rad 3450 (.spc (.rad 3416 (.leaf 9) (.leaf 8)) (.leaf 8) (.rad 3416 (.spc (.leaf 8) (.leaf 8)
  (.leaf 8)) (.leaf 10))) (.spc (.leaf 9) (.leaf 8) (.rad 3484 (.leaf 9) (.leaf 9)))

private lemma cert098P5_014_valid :
    checkCsCertBary 98 100 20000 6 16 6 3383 3518 cert098P5_014 = true := by
  decide

private def cert098P5_015 : CsCertBary :=
  .rad 3450 (.leaf 9) (.leaf 9)

private lemma cert098P5_015_valid :
    checkCsCertBary 98 100 20000 6 17 6 3383 3518 cert098P5_015 = true := by
  decide

private def cert098P5_016 : CsCertBary :=
  .rad 3416 (.spc (.leaf 8) (.leaf 8) (.leaf 10)) (.spc (.leaf 9) (.leaf 8) (.leaf 10))

private lemma cert098P5_016_valid :
    checkCsCertBary 98 100 20000 7 32 14 3383 3450 cert098P5_016 = true := by
  decide

private def cert098P5_017 : CsCertBary :=
  .rad 3416 (.leaf 9) (.leaf 9)

private lemma cert098P5_017_valid :
    checkCsCertBary 98 100 20000 7 33 14 3383 3450 cert098P5_017 = true := by
  decide

private def cert098P5_018 : CsCertBary :=
  .rad 3416 (.spc (.rad 3399 (.leaf 10) (.leaf 10)) (.leaf 9) (.rad 3399 (.leaf 10) (.leaf 10)))
  (.spc (.rad 3433 (.leaf 10) (.leaf 10)) (.leaf 9) (.rad 3433 (.leaf 9) (.leaf 10)))

private lemma cert098P5_018_valid :
    checkCsCertBary 98 100 20000 7 32 15 3383 3450 cert098P5_018 = true := by
  decide

private def cert098P5_019 : CsCertBary :=
  .rad 3484 (.spc (.leaf 9) (.leaf 8) (.leaf 10)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P5_019_valid :
    checkCsCertBary 98 100 20000 7 32 14 3450 3518 cert098P5_019 = true := by
  decide

private def cert098P5_020 : CsCertBary :=
  .leaf 10

private lemma cert098P5_020_valid :
    checkCsCertBary 98 100 20000 7 33 14 3450 3518 cert098P5_020 = true := by
  decide

private def cert098P5_021 : CsCertBary :=
  .rad 3484 (.spc (.rad 3467 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 3467 (.leaf 9) (.leaf 9))) (.spc
  (.leaf 10) (.leaf 9) (.rad 3501 (.leaf 9) (.leaf 9)))

private lemma cert098P5_021_valid :
    checkCsCertBary 98 100 20000 7 32 15 3450 3518 cert098P5_021 = true := by
  decide

private def cert098P5_022 : CsCertBary :=
  .rad 3653 (.spc (.leaf 9) (.leaf 6) (.rad 3585 (.leaf 8) (.leaf 8))) (.spc (.leaf 9) (.leaf 7)
  (.rad 3721 (.leaf 8) (.leaf 8)))

private lemma cert098P5_022_valid :
    checkCsCertBary 98 100 20000 5 8 2 3518 3789 cert098P5_022 = true := by
  decide

private def cert098P5_023 : CsCertBary :=
  .rad 3653 (.leaf 8) (.leaf 7)

private lemma cert098P5_023_valid :
    checkCsCertBary 98 100 20000 5 9 2 3518 3789 cert098P5_023 = true := by
  decide

private def cert098P5_024 : CsCertBary :=
  .rad 3585 (.spc (.leaf 8) (.leaf 7) (.rad 3551 (.leaf 8) (.leaf 8))) (.spc (.leaf 8) (.leaf 7)
  (.leaf 9))

private lemma cert098P5_024_valid :
    checkCsCertBary 98 100 20000 6 16 6 3518 3653 cert098P5_024 = true := by
  decide

private def cert098P5_025 : CsCertBary :=
  .rad 3585 (.leaf 8) (.leaf 7)

private lemma cert098P5_025_valid :
    checkCsCertBary 98 100 20000 6 17 6 3518 3653 cert098P5_025 = true := by
  decide

private def cert098P5_026 : CsCertBary :=
  .rad 3585 (.spc (.rad 3551 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.leaf 10)) (.leaf 9) (.rad 3551
  (.spc (.leaf 9) (.leaf 8) (.leaf 10)) (.spc (.leaf 9) (.leaf 8) (.leaf 9)))) (.spc (.rad 3619
  (.leaf 8) (.leaf 8)) (.leaf 8) (.rad 3619 (.leaf 8) (.leaf 9)))

private lemma cert098P5_026_valid :
    checkCsCertBary 98 100 20000 6 16 7 3518 3653 cert098P5_026 = true := by
  decide

private def cert098P5_027 : CsCertBary :=
  .spc (.rad 3721 (.spc (.leaf 7) (.leaf 7) (.leaf 9)) (.leaf 9)) (.leaf 8) (.rad 3721 (.spc
  (.leaf 10) (.leaf 7) (.leaf 9)) (.spc (.leaf 8) (.leaf 7) (.leaf 9)))

private lemma cert098P5_027_valid :
    checkCsCertBary 98 100 20000 5 8 3 3653 3789 cert098P5_027 = true := by
  decide

private def cert098P5_028 : CsCertBary :=
  .rad 4060 (.spc (.leaf 7) (.leaf 5) (.rad 3924 (.leaf 9) (.leaf 8))) (.spc (.leaf 7) (.leaf 6)
  (.rad 4195 (.leaf 9) (.leaf 8)))

private lemma cert098P5_028_valid :
    checkCsCertBary 98 100 20000 4 4 0 3789 4331 cert098P5_028 = true := by
  decide

private def cert098P5_029 : CsCertBary :=
  .rad 4060 (.leaf 8) (.leaf 7)

private lemma cert098P5_029_valid :
    checkCsCertBary 98 100 20000 4 5 0 3789 4331 cert098P5_029 = true := by
  decide

private def cert098P5_030 : CsCertBary :=
  .spc (.rad 3924 (.spc (.leaf 8) (.leaf 6) (.rad 3856 (.leaf 8) (.leaf 8))) (.spc (.leaf 8)
  (.leaf 7) (.leaf 9))) (.rad 3924 (.leaf 7) (.leaf 7)) (.rad 3924 (.spc (.rad 3856 (.leaf 8)
  (.leaf 8)) (.leaf 7) (.rad 3856 (.leaf 9) (.leaf 8))) (.spc (.leaf 9) (.leaf 7) (.leaf 9)))

private lemma cert098P5_030_valid :
    checkCsCertBary 98 100 20000 4 4 1 3789 4060 cert098P5_030 = true := by
  decide

private def cert098P5_031 : CsCertBary :=
  .spc (.rad 4195 (.spc (.leaf 8) (.leaf 6) (.leaf 9)) (.spc (.leaf 8) (.leaf 6) (.leaf 9)))
  (.leaf 9) (.rad 4195 (.spc (.leaf 9) (.leaf 7) (.leaf 9)) (.spc (.leaf 10) (.leaf 7) (.leaf
  10)))

private lemma cert098P5_031_valid :
    checkCsCertBary 98 100 20000 4 4 1 4060 4331 cert098P5_031 = true := by
  decide

private def cert098P5_032 : CsCertBary :=
  .rad 3789 (.spc (.rad 3518 (.leaf 8) (.leaf 7)) (.rad 3518 (.spc (.leaf 5) (.leaf 6) (.leaf 8))
  (.leaf 9)) (.rad 3518 (.spc (.leaf 7) (.leaf 8) (.rad 3383 (.leaf 8) (.leaf 6))) (.spc (.leaf 6)
  (.leaf 6) (.leaf 7)))) (.spc (.rad 4060 (.leaf 6) (.leaf 6)) (.rad 4060 (.leaf 8) (.leaf 6))
  (.rad 4060 (.spc (.leaf 6) (.leaf 7) (.leaf 7)) (.spc (.leaf 6) (.leaf 6) (.leaf 7))))

private lemma cert098P5_032_valid :
    checkCsCertBary 98 100 20000 3 3 0 3248 4331 cert098P5_032 = true := by
  decide

private def cert098P5_033 : CsCertBary :=
  .rad 3281 (.spc (.rad 3264 (.leaf 9) (.leaf 10)) (.leaf 8) (.leaf 10)) (.spc (.rad 3298 (.leaf
  10) (.leaf 10)) (.leaf 9) (.leaf 10))

private lemma cert098P5_033_valid :
    checkCsCertBary 98 100 20000 7 32 16 3248 3315 cert098P5_033 = true := by
  decide

private def cert098P5_034 : CsCertBary :=
  .rad 3281 (.leaf 9) (.leaf 9)

private lemma cert098P5_034_valid :
    checkCsCertBary 98 100 20000 7 33 16 3248 3315 cert098P5_034 = true := by
  decide

private def cert098P5_035 : CsCertBary :=
  .rad 3281 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P5_035_valid :
    checkCsCertBary 98 100 20000 7 32 17 3248 3315 cert098P5_035 = true := by
  decide

private def cert098P5_036 : CsCertBary :=
  .spc (.rad 3332 (.leaf 10) (.spc (.leaf 9) (.leaf 9) (.leaf 9))) (.leaf 9) (.rad 3332 (.leaf 9)
  (.leaf 9))

private lemma cert098P5_036_valid :
    checkCsCertBary 98 100 20000 7 32 16 3315 3349 cert098P5_036 = true := by
  decide

private def cert098P5_037 : CsCertBary :=
  .spc (.rad 3366 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 9)))
  (.leaf 9) (.rad 3366 (.leaf 10) (.leaf 10))

private lemma cert098P5_037_valid :
    checkCsCertBary 98 100 20000 7 32 16 3349 3383 cert098P5_037 = true := by
  decide

private def cert098P5_038 : CsCertBary :=
  .leaf 10

private lemma cert098P5_038_valid :
    checkCsCertBary 98 100 20000 7 33 16 3315 3383 cert098P5_038 = true := by
  decide

private def cert098P5_039 : CsCertBary :=
  .rad 3349 (.spc (.leaf 9) (.leaf 8) (.leaf 10)) (.spc (.leaf 10) (.leaf 8) (.leaf 9))

private lemma cert098P5_039_valid :
    checkCsCertBary 98 100 20000 7 32 17 3315 3383 cert098P5_039 = true := by
  decide

private def cert098P5_040 : CsCertBary :=
  .rad 3315 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))

private lemma cert098P5_040_valid :
    checkCsCertBary 98 100 20000 6 17 8 3248 3383 cert098P5_040 = true := by
  decide

private def cert098P5_041 : CsCertBary :=
  .spc (.rad 3281 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 8) (.leaf 9)))
  (.leaf 10) (.rad 3281 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8)))

private lemma cert098P5_041_valid :
    checkCsCertBary 98 100 20000 6 16 9 3248 3315 cert098P5_041 = true := by
  decide

private def cert098P5_042 : CsCertBary :=
  .spc (.rad 3349 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 9)))
  (.leaf 9) (.rad 3349 (.leaf 10) (.leaf 9))

private lemma cert098P5_042_valid :
    checkCsCertBary 98 100 20000 6 16 9 3315 3383 cert098P5_042 = true := by
  decide

private def cert098P5_043 : CsCertBary :=
  .rad 3416 (.spc (.rad 3399 (.leaf 10) (.leaf 10)) (.leaf 9) (.rad 3399 (.leaf 10) (.leaf 10)))
  (.spc (.rad 3433 (.leaf 9) (.leaf 10)) (.leaf 9) (.rad 3433 (.leaf 10) (.leaf 10)))

private lemma cert098P5_043_valid :
    checkCsCertBary 98 100 20000 7 32 16 3383 3450 cert098P5_043 = true := by
  decide

private def cert098P5_044 : CsCertBary :=
  .rad 3416 (.leaf 9) (.leaf 9)

private lemma cert098P5_044_valid :
    checkCsCertBary 98 100 20000 7 33 16 3383 3450 cert098P5_044 = true := by
  decide

private def cert098P5_045 : CsCertBary :=
  .rad 3416 (.spc (.leaf 10) (.leaf 8) (.leaf 8)) (.spc (.leaf 10) (.leaf 8) (.leaf 9))

private lemma cert098P5_045_valid :
    checkCsCertBary 98 100 20000 7 32 17 3383 3450 cert098P5_045 = true := by
  decide

private def cert098P5_046 : CsCertBary :=
  .rad 3484 (.spc (.rad 3467 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 3467 (.leaf 9) (.leaf 9))) (.spc
  (.rad 3501 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 10))

private lemma cert098P5_046_valid :
    checkCsCertBary 98 100 20000 7 32 16 3450 3518 cert098P5_046 = true := by
  decide

private def cert098P5_047 : CsCertBary :=
  .leaf 10

private lemma cert098P5_047_valid :
    checkCsCertBary 98 100 20000 7 33 16 3450 3518 cert098P5_047 = true := by
  decide

private def cert098P5_048 : CsCertBary :=
  .rad 3484 (.spc (.leaf 10) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P5_048_valid :
    checkCsCertBary 98 100 20000 7 32 17 3450 3518 cert098P5_048 = true := by
  decide

private def cert098P5_049 : CsCertBary :=
  .rad 3450 (.leaf 9) (.leaf 9)

private lemma cert098P5_049_valid :
    checkCsCertBary 98 100 20000 6 17 8 3383 3518 cert098P5_049 = true := by
  decide

private def cert098P5_050 : CsCertBary :=
  .rad 3450 (.spc (.rad 3416 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 10)) (.leaf 8) (.rad 3416
  (.leaf 9) (.leaf 8))) (.spc (.rad 3484 (.leaf 9) (.leaf 9)) (.leaf 8) (.leaf 9))

private lemma cert098P5_050_valid :
    checkCsCertBary 98 100 20000 6 16 9 3383 3518 cert098P5_050 = true := by
  decide

private def cert098P5_051 : CsCertBary :=
  .rad 3383 (.spc (.leaf 8) (.leaf 6) (.leaf 6)) (.spc (.leaf 7) (.leaf 6) (.leaf 7))

private lemma cert098P5_051_valid :
    checkCsCertBary 98 100 20000 5 9 4 3248 3518 cert098P5_051 = true := by
  decide

private def cert098P5_052 : CsCertBary :=
  .rad 3383 (.spc (.rad 3315 (.spc (.leaf 10) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 7)
  (.leaf 8))) (.leaf 9) (.leaf 9)) (.spc (.rad 3450 (.spc (.leaf 8) (.leaf 7) (.leaf 7)) (.leaf
  9)) (.leaf 7) (.leaf 9))

private lemma cert098P5_052_valid :
    checkCsCertBary 98 100 20000 5 8 5 3248 3518 cert098P5_052 = true := by
  decide

private def cert098P5_053 : CsCertBary :=
  .rad 3585 (.spc (.rad 3551 (.spc (.leaf 10) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8)
  (.leaf 9))) (.leaf 9) (.rad 3551 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.leaf 10))) (.spc (.rad
  3619 (.leaf 8) (.leaf 9)) (.leaf 8) (.rad 3619 (.leaf 8) (.leaf 8)))

private lemma cert098P5_053_valid :
    checkCsCertBary 98 100 20000 6 16 8 3518 3653 cert098P5_053 = true := by
  decide

private def cert098P5_054 : CsCertBary :=
  .rad 3585 (.leaf 8) (.leaf 7)

private lemma cert098P5_054_valid :
    checkCsCertBary 98 100 20000 6 17 8 3518 3653 cert098P5_054 = true := by
  decide

private def cert098P5_055 : CsCertBary :=
  .rad 3585 (.spc (.rad 3551 (.leaf 8) (.leaf 8)) (.leaf 7) (.leaf 8)) (.spc (.leaf 9) (.leaf 7)
  (.leaf 8))

private lemma cert098P5_055_valid :
    checkCsCertBary 98 100 20000 6 16 9 3518 3653 cert098P5_055 = true := by
  decide

private def cert098P5_056 : CsCertBary :=
  .spc (.rad 3721 (.spc (.leaf 9) (.leaf 7) (.leaf 10)) (.spc (.leaf 9) (.leaf 7) (.leaf 8)))
  (.leaf 9) (.rad 3721 (.spc (.leaf 9) (.leaf 7) (.leaf 7)) (.leaf 9))

private lemma cert098P5_056_valid :
    checkCsCertBary 98 100 20000 5 8 4 3653 3789 cert098P5_056 = true := by
  decide

private def cert098P5_057 : CsCertBary :=
  .rad 3653 (.spc (.leaf 7) (.leaf 6) (.leaf 7)) (.spc (.leaf 7) (.leaf 7) (.leaf 7))

private lemma cert098P5_057_valid :
    checkCsCertBary 98 100 20000 5 9 4 3518 3789 cert098P5_057 = true := by
  decide

private def cert098P5_058 : CsCertBary :=
  .rad 3653 (.spc (.rad 3585 (.leaf 8) (.leaf 8)) (.leaf 6) (.leaf 9)) (.spc (.rad 3721 (.leaf 8)
  (.leaf 8)) (.leaf 7) (.leaf 9))

private lemma cert098P5_058_valid :
    checkCsCertBary 98 100 20000 5 8 5 3518 3789 cert098P5_058 = true := by
  decide

private def cert098P5_059 : CsCertBary :=
  .rad 3518 (.spc (.rad 3383 (.leaf 8) (.leaf 8)) (.rad 3383 (.leaf 8) (.leaf 8)) (.rad 3383
  (.leaf 8) (.leaf 7))) (.spc (.rad 3653 (.leaf 8) (.leaf 8)) (.leaf 10) (.leaf 9))

private lemma cert098P5_059_valid :
    checkCsCertBary 98 100 20000 4 5 2 3248 3789 cert098P5_059 = true := by
  decide

private def cert098P5_060 : CsCertBary :=
  .rad 3518 (.spc (.rad 3383 (.leaf 8) (.leaf 8)) (.leaf 8) (.leaf 6)) (.spc (.rad 3653 (.leaf 9)
  (.leaf 9)) (.leaf 8) (.leaf 7))

private lemma cert098P5_060_valid :
    checkCsCertBary 98 100 20000 4 4 3 3248 3789 cert098P5_060 = true := by
  decide

private def cert098P5_061 : CsCertBary :=
  .spc (.rad 3924 (.spc (.rad 3856 (.leaf 9) (.leaf 8)) (.leaf 8) (.rad 3856 (.leaf 8) (.leaf 8)))
  (.spc (.leaf 9) (.leaf 7) (.leaf 9))) (.rad 3924 (.spc (.leaf 7) (.leaf 6) (.leaf 6)) (.spc
  (.leaf 7) (.leaf 6) (.leaf 7))) (.rad 3924 (.spc (.rad 3856 (.leaf 8) (.leaf 8)) (.leaf 7)
  (.leaf 8)) (.spc (.leaf 9) (.leaf 7) (.leaf 9)))

private lemma cert098P5_061_valid :
    checkCsCertBary 98 100 20000 4 4 2 3789 4060 cert098P5_061 = true := by
  decide

private def cert098P5_062 : CsCertBary :=
  .rad 4195 (.spc (.leaf 10) (.leaf 7) (.rad 4127 (.leaf 8) (.leaf 8))) (.spc (.rad 4263 (.leaf 8)
  (.leaf 8)) (.leaf 7) (.rad 4263 (.leaf 9) (.leaf 9)))

private lemma cert098P5_062_valid :
    checkCsCertBary 98 100 20000 5 8 4 4060 4331 cert098P5_062 = true := by
  decide

private def cert098P5_063 : CsCertBary :=
  .rad 4195 (.leaf 10) (.leaf 9)

private lemma cert098P5_063_valid :
    checkCsCertBary 98 100 20000 5 9 4 4060 4331 cert098P5_063 = true := by
  decide

private def cert098P5_064 : CsCertBary :=
  .rad 4195 (.spc (.rad 4127 (.leaf 8) (.leaf 8)) (.leaf 8) (.rad 4127 (.leaf 8) (.leaf 8))) (.spc
  (.rad 4263 (.leaf 9) (.leaf 10)) (.leaf 8) (.rad 4263 (.leaf 9) (.leaf 9)))

private lemma cert098P5_064_valid :
    checkCsCertBary 98 100 20000 5 8 5 4060 4331 cert098P5_064 = true := by
  decide

private def cert098P5_065 : CsCertBary :=
  .rad 4060 (.spc (.rad 3924 (.leaf 7) (.leaf 7)) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 7)
  (.leaf 9))

private lemma cert098P5_065_valid :
    checkCsCertBary 98 100 20000 4 5 2 3789 4331 cert098P5_065 = true := by
  decide

private def cert098P5_066 : CsCertBary :=
  .spc (.rad 3924 (.spc (.leaf 7) (.leaf 6) (.leaf 6)) (.spc (.leaf 8) (.leaf 7) (.leaf 7))) (.rad
  3924 (.leaf 7) (.leaf 7)) (.leaf 10)

private lemma cert098P5_066_valid :
    checkCsCertBary 98 100 20000 4 4 3 3789 4060 cert098P5_066 = true := by
  decide

private def cert098P5_067 : CsCertBary :=
  .spc (.rad 4195 (.spc (.leaf 9) (.leaf 7) (.leaf 8)) (.spc (.leaf 10) (.leaf 7) (.leaf 8)))
  (.rad 4195 (.leaf 8) (.leaf 8)) (.rad 4195 (.leaf 9) (.spc (.leaf 7) (.leaf 6) (.leaf 7)))

private lemma cert098P5_067_valid :
    checkCsCertBary 98 100 20000 4 4 3 4060 4331 cert098P5_067 = true := by
  decide

/-- Certified $0.98$ lower bound on cylinder `(L=2, a=1, b=0)` and
radius interval `[3248/20000, 4331/20000]`. -/
theorem csBound098_2_1_0_hi : CsBoundBary 98 100 20000 2 1 0 3248 4331 :=
  (csBary_spc (csBary_rad 3789 (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P5_000_valid) (csBary_leaf (by decide) (by decide) cert098P5_001_valid) (csBary_rad 3518
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P5_002_valid) (csBary_leaf (by decide)
  (by decide) cert098P5_003_valid) (csBary_rad 3383 (csBary_spc (csBary_rad 3315 (csBary_leaf (by
  decide) (by decide) cert098P5_004_valid) (csBary_leaf (by decide) (by decide)
  cert098P5_005_valid)) (csBary_leaf (by decide) (by decide) cert098P5_006_valid) (csBary_rad 3315
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P5_007_valid) (csBary_leaf (by decide)
  (by decide) cert098P5_008_valid) (csBary_leaf (by decide) (by decide) cert098P5_009_valid))
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P5_010_valid) (csBary_leaf (by decide)
  (by decide) cert098P5_011_valid) (csBary_rad 3349 (csBary_leaf (by decide) (by decide)
  cert098P5_012_valid) (csBary_leaf (by decide) (by decide) cert098P5_013_valid))))) (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P5_014_valid) (csBary_leaf (by decide) (by decide)
  cert098P5_015_valid) (csBary_rad 3450 (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P5_016_valid) (csBary_leaf (by decide) (by decide) cert098P5_017_valid) (csBary_leaf (by
  decide) (by decide) cert098P5_018_valid)) (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P5_019_valid) (csBary_leaf (by decide) (by decide) cert098P5_020_valid) (csBary_leaf (by
  decide) (by decide) cert098P5_021_valid)))))) (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P5_022_valid) (csBary_leaf (by decide) (by decide) cert098P5_023_valid) (csBary_rad 3653
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P5_024_valid) (csBary_leaf (by decide)
  (by decide) cert098P5_025_valid) (csBary_leaf (by decide) (by decide) cert098P5_026_valid))
  (csBary_leaf (by decide) (by decide) cert098P5_027_valid))))) (csBary_spc (csBary_leaf (by
  decide) (by decide) cert098P5_028_valid) (csBary_leaf (by decide) (by decide)
  cert098P5_029_valid) (csBary_rad 4060 (csBary_leaf (by decide) (by decide) cert098P5_030_valid)
  (csBary_leaf (by decide) (by decide) cert098P5_031_valid)))) (csBary_leaf (by decide) (by
  decide) cert098P5_032_valid) (csBary_rad 3789 (csBary_spc (csBary_rad 3518 (csBary_spc
  (csBary_rad 3383 (csBary_spc (csBary_rad 3315 (csBary_spc (csBary_leaf (by decide) (by decide)
  cert098P5_033_valid) (csBary_leaf (by decide) (by decide) cert098P5_034_valid) (csBary_leaf (by
  decide) (by decide) cert098P5_035_valid)) (csBary_spc (csBary_rad 3349 (csBary_leaf (by decide)
  (by decide) cert098P5_036_valid) (csBary_leaf (by decide) (by decide) cert098P5_037_valid))
  (csBary_leaf (by decide) (by decide) cert098P5_038_valid) (csBary_leaf (by decide) (by decide)
  cert098P5_039_valid))) (csBary_leaf (by decide) (by decide) cert098P5_040_valid) (csBary_rad
  3315 (csBary_leaf (by decide) (by decide) cert098P5_041_valid) (csBary_leaf (by decide) (by
  decide) cert098P5_042_valid))) (csBary_spc (csBary_rad 3450 (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P5_043_valid) (csBary_leaf (by decide) (by decide) cert098P5_044_valid)
  (csBary_leaf (by decide) (by decide) cert098P5_045_valid)) (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P5_046_valid) (csBary_leaf (by decide) (by decide) cert098P5_047_valid)
  (csBary_leaf (by decide) (by decide) cert098P5_048_valid))) (csBary_leaf (by decide) (by decide)
  cert098P5_049_valid) (csBary_leaf (by decide) (by decide) cert098P5_050_valid))) (csBary_leaf
  (by decide) (by decide) cert098P5_051_valid) (csBary_leaf (by decide) (by decide)
  cert098P5_052_valid)) (csBary_spc (csBary_rad 3653 (csBary_spc (csBary_leaf (by decide) (by
  decide) cert098P5_053_valid) (csBary_leaf (by decide) (by decide) cert098P5_054_valid)
  (csBary_leaf (by decide) (by decide) cert098P5_055_valid)) (csBary_leaf (by decide) (by decide)
  cert098P5_056_valid)) (csBary_leaf (by decide) (by decide) cert098P5_057_valid) (csBary_leaf (by
  decide) (by decide) cert098P5_058_valid))) (csBary_leaf (by decide) (by decide)
  cert098P5_059_valid) (csBary_leaf (by decide) (by decide) cert098P5_060_valid)) (csBary_spc
  (csBary_rad 4060 (csBary_leaf (by decide) (by decide) cert098P5_061_valid) (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P5_062_valid) (csBary_leaf (by decide) (by decide)
  cert098P5_063_valid) (csBary_leaf (by decide) (by decide) cert098P5_064_valid))) (csBary_leaf
  (by decide) (by decide) cert098P5_065_valid) (csBary_rad 4060 (csBary_leaf (by decide) (by
  decide) cert098P5_066_valid) (csBary_leaf (by decide) (by decide) cert098P5_067_valid)))))

end Papers.arxiv_2301_08298
