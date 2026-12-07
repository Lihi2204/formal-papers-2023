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
# Unconditional $0.98 \le C^s(S)$ Certified Branch-and-Bound Cover (Part 4 of 5)
-/

public section

namespace Papers.arxiv_2301_08298

private def cert098P4_000 : CsCertBary :=
  .spc (.rad 2722 (.leaf 10) (.leaf 10)) (.rad 2722 (.leaf 9) (.leaf 9)) (.rad 2722 (.leaf 10)
  (.spc (.leaf 9) (.leaf 9) (.leaf 9)))

private lemma cert098P4_000_valid :
    checkCsCertBary 98 100 20000 7 32 16 2706 2739 cert098P4_000 = true := by
  decide

private def cert098P4_001 : CsCertBary :=
  .spc (.rad 2756 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))) (.rad
  2756 (.leaf 10) (.leaf 9)) (.rad 2756 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.leaf 10))

private lemma cert098P4_001_valid :
    checkCsCertBary 98 100 20000 7 32 16 2739 2773 cert098P4_001 = true := by
  decide

private def cert098P4_002 : CsCertBary :=
  .rad 2739 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P4_002_valid :
    checkCsCertBary 98 100 20000 7 33 16 2706 2773 cert098P4_002 = true := by
  decide

private def cert098P4_003 : CsCertBary :=
  .rad 2739 (.spc (.rad 2722 (.leaf 10) (.leaf 10)) (.leaf 10) (.leaf 10)) (.spc (.rad 2756 (.leaf
  10) (.leaf 10)) (.leaf 10) (.leaf 10))

private lemma cert098P4_003_valid :
    checkCsCertBary 98 100 20000 7 32 17 2706 2773 cert098P4_003 = true := by
  decide

private def cert098P4_004 : CsCertBary :=
  .spc (.rad 2790 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 10)))
  (.rad 2790 (.leaf 9) (.leaf 9)) (.rad 2790 (.leaf 10) (.spc (.leaf 9) (.leaf 9) (.leaf 9)))

private lemma cert098P4_004_valid :
    checkCsCertBary 98 100 20000 7 32 16 2773 2807 cert098P4_004 = true := by
  decide

private def cert098P4_005 : CsCertBary :=
  .rad 2824 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P4_005_valid :
    checkCsCertBary 98 100 20000 8 64 32 2807 2841 cert098P4_005 = true := by
  decide

private def cert098P4_006 : CsCertBary :=
  .rad 2824 (.leaf 10) (.leaf 9)

private lemma cert098P4_006_valid :
    checkCsCertBary 98 100 20000 8 65 32 2807 2841 cert098P4_006 = true := by
  decide

private def cert098P4_007 : CsCertBary :=
  .rad 2824 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))

private lemma cert098P4_007_valid :
    checkCsCertBary 98 100 20000 8 64 33 2807 2841 cert098P4_007 = true := by
  decide

private def cert098P4_008 : CsCertBary :=
  .rad 2807 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P4_008_valid :
    checkCsCertBary 98 100 20000 7 33 16 2773 2841 cert098P4_008 = true := by
  decide

private def cert098P4_009 : CsCertBary :=
  .rad 2807 (.spc (.rad 2790 (.leaf 10) (.leaf 10)) (.leaf 10) (.rad 2790 (.leaf 9) (.leaf 10)))
  (.spc (.rad 2824 (.leaf 10) (.leaf 10)) (.leaf 10) (.rad 2824 (.leaf 10) (.leaf 9)))

private lemma cert098P4_009_valid :
    checkCsCertBary 98 100 20000 7 32 17 2773 2841 cert098P4_009 = true := by
  decide

private def cert098P4_010 : CsCertBary :=
  .rad 2773 (.spc (.rad 2739 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 9)) (.spc (.rad 2807 (.leaf 8)
  (.leaf 9)) (.leaf 9) (.leaf 9))

private lemma cert098P4_010_valid :
    checkCsCertBary 98 100 20000 6 17 8 2706 2841 cert098P4_010 = true := by
  decide

private def cert098P4_011 : CsCertBary :=
  .spc (.rad 2739 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8)))
  (.leaf 10) (.rad 2739 (.leaf 9) (.leaf 9))

private lemma cert098P4_011_valid :
    checkCsCertBary 98 100 20000 6 16 9 2706 2773 cert098P4_011 = true := by
  decide

private def cert098P4_012 : CsCertBary :=
  .spc (.rad 2807 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf 9)))
  (.leaf 10) (.rad 2807 (.leaf 9) (.leaf 10))

private lemma cert098P4_012_valid :
    checkCsCertBary 98 100 20000 6 16 9 2773 2841 cert098P4_012 = true := by
  decide

private def cert098P4_013 : CsCertBary :=
  .rad 2858 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 10) (.leaf 10))

private lemma cert098P4_013_valid :
    checkCsCertBary 98 100 20000 8 64 32 2841 2875 cert098P4_013 = true := by
  decide

private def cert098P4_014 : CsCertBary :=
  .rad 2858 (.leaf 10) (.leaf 9)

private lemma cert098P4_014_valid :
    checkCsCertBary 98 100 20000 8 65 32 2841 2875 cert098P4_014 = true := by
  decide

private def cert098P4_015 : CsCertBary :=
  .rad 2858 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 9))

private lemma cert098P4_015_valid :
    checkCsCertBary 98 100 20000 8 64 33 2841 2875 cert098P4_015 = true := by
  decide

private def cert098P4_016 : CsCertBary :=
  .rad 2892 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.rad 2900 (.leaf 10) (.leaf 10)) (.leaf
  9) (.leaf 10))

private lemma cert098P4_016_valid :
    checkCsCertBary 98 100 20000 8 64 32 2875 2909 cert098P4_016 = true := by
  decide

private def cert098P4_017 : CsCertBary :=
  .rad 2892 (.leaf 9) (.leaf 9)

private lemma cert098P4_017_valid :
    checkCsCertBary 98 100 20000 8 65 32 2875 2909 cert098P4_017 = true := by
  decide

private def cert098P4_018 : CsCertBary :=
  .rad 2892 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 9))

private lemma cert098P4_018_valid :
    checkCsCertBary 98 100 20000 8 64 33 2875 2909 cert098P4_018 = true := by
  decide

private def cert098P4_019 : CsCertBary :=
  .rad 2875 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))

private lemma cert098P4_019_valid :
    checkCsCertBary 98 100 20000 7 33 16 2841 2909 cert098P4_019 = true := by
  decide

private def cert098P4_020 : CsCertBary :=
  .rad 2875 (.spc (.rad 2858 (.leaf 10) (.leaf 10)) (.leaf 10) (.rad 2858 (.leaf 9) (.leaf 9)))
  (.spc (.rad 2892 (.leaf 10) (.leaf 10)) (.leaf 9) (.leaf 10))

private lemma cert098P4_020_valid :
    checkCsCertBary 98 100 20000 7 32 17 2841 2909 cert098P4_020 = true := by
  decide

private def cert098P4_021 : CsCertBary :=
  .rad 2926 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P4_021_valid :
    checkCsCertBary 98 100 20000 8 64 32 2909 2943 cert098P4_021 = true := by
  decide

private def cert098P4_022 : CsCertBary :=
  .rad 2926 (.leaf 10) (.leaf 10)

private lemma cert098P4_022_valid :
    checkCsCertBary 98 100 20000 8 65 32 2909 2943 cert098P4_022 = true := by
  decide

private def cert098P4_023 : CsCertBary :=
  .rad 2926 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 9))

private lemma cert098P4_023_valid :
    checkCsCertBary 98 100 20000 8 64 33 2909 2943 cert098P4_023 = true := by
  decide

private def cert098P4_024 : CsCertBary :=
  .spc (.rad 2960 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 9) (.leaf 9) (.leaf 9)))
  (.rad 2960 (.leaf 9) (.leaf 9)) (.rad 2960 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 9)
  (.leaf 9) (.leaf 9)))

private lemma cert098P4_024_valid :
    checkCsCertBary 98 100 20000 7 32 16 2943 2977 cert098P4_024 = true := by
  decide

private def cert098P4_025 : CsCertBary :=
  .rad 2943 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma cert098P4_025_valid :
    checkCsCertBary 98 100 20000 7 33 16 2909 2977 cert098P4_025 = true := by
  decide

private def cert098P4_026 : CsCertBary :=
  .rad 2943 (.spc (.rad 2926 (.leaf 10) (.leaf 10)) (.leaf 9) (.leaf 9)) (.spc (.rad 2960 (.leaf
  10) (.leaf 9)) (.leaf 9) (.leaf 10))

private lemma cert098P4_026_valid :
    checkCsCertBary 98 100 20000 7 32 17 2909 2977 cert098P4_026 = true := by
  decide

private def cert098P4_027 : CsCertBary :=
  .rad 2909 (.spc (.rad 2875 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 8)
  (.leaf 9))

private lemma cert098P4_027_valid :
    checkCsCertBary 98 100 20000 6 17 8 2841 2977 cert098P4_027 = true := by
  decide

private def cert098P4_028 : CsCertBary :=
  .spc (.rad 2875 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 9)))
  (.rad 2875 (.leaf 9) (.leaf 9)) (.rad 2875 (.leaf 10) (.spc (.leaf 9) (.leaf 8) (.leaf 8)))

private lemma cert098P4_028_valid :
    checkCsCertBary 98 100 20000 6 16 9 2841 2909 cert098P4_028 = true := by
  decide

private def cert098P4_029 : CsCertBary :=
  .spc (.rad 2943 (.spc (.leaf 10) (.leaf 8) (.leaf 9)) (.spc (.leaf 10) (.leaf 8) (.leaf 10)))
  (.rad 2943 (.leaf 8) (.leaf 9)) (.rad 2943 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9)
  (.leaf 8) (.leaf 8)))

private lemma cert098P4_029_valid :
    checkCsCertBary 98 100 20000 6 16 9 2909 2977 cert098P4_029 = true := by
  decide

private def cert098P4_030 : CsCertBary :=
  .rad 2841 (.spc (.rad 2773 (.leaf 9) (.leaf 9)) (.leaf 7) (.leaf 10)) (.spc (.rad 2909 (.leaf 8)
  (.leaf 8)) (.leaf 7) (.leaf 8))

private lemma cert098P4_030_valid :
    checkCsCertBary 98 100 20000 5 9 4 2706 2977 cert098P4_030 = true := by
  decide

private def cert098P4_031 : CsCertBary :=
  .rad 2841 (.spc (.rad 2773 (.spc (.leaf 8) (.leaf 7) (.leaf 7)) (.spc (.leaf 9) (.leaf 7) (.leaf
  7))) (.rad 2773 (.leaf 7) (.leaf 8)) (.leaf 8)) (.spc (.rad 2909 (.spc (.leaf 9) (.leaf 7)
  (.leaf 7)) (.spc (.leaf 9) (.leaf 7) (.leaf 8))) (.leaf 9) (.leaf 8))

private lemma cert098P4_031_valid :
    checkCsCertBary 98 100 20000 5 8 5 2706 2977 cert098P4_031 = true := by
  decide

private def cert098P4_032 : CsCertBary :=
  .rad 3010 (.spc (.rad 2993 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 9) (.leaf
  9))) (.leaf 10) (.rad 2993 (.leaf 10) (.leaf 10))) (.spc (.rad 3027 (.leaf 10) (.leaf 10))
  (.leaf 9) (.rad 3027 (.leaf 10) (.leaf 9)))

private lemma cert098P4_032_valid :
    checkCsCertBary 98 100 20000 7 32 16 2977 3044 cert098P4_032 = true := by
  decide

private def cert098P4_033 : CsCertBary :=
  .rad 3010 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))

private lemma cert098P4_033_valid :
    checkCsCertBary 98 100 20000 7 33 16 2977 3044 cert098P4_033 = true := by
  decide

private def cert098P4_034 : CsCertBary :=
  .rad 3010 (.spc (.rad 2993 (.leaf 9) (.leaf 9)) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9)
  (.rad 3027 (.leaf 9) (.leaf 9)))

private lemma cert098P4_034_valid :
    checkCsCertBary 98 100 20000 7 32 17 2977 3044 cert098P4_034 = true := by
  decide

private def cert098P4_035 : CsCertBary :=
  .rad 3078 (.spc (.rad 3061 (.leaf 10) (.leaf 9)) (.leaf 8) (.leaf 10)) (.spc (.leaf 9) (.leaf 9)
  (.leaf 9))

private lemma cert098P4_035_valid :
    checkCsCertBary 98 100 20000 7 32 16 3044 3112 cert098P4_035 = true := by
  decide

private def cert098P4_036 : CsCertBary :=
  .rad 3078 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 10)

private lemma cert098P4_036_valid :
    checkCsCertBary 98 100 20000 7 33 16 3044 3112 cert098P4_036 = true := by
  decide

private def cert098P4_037 : CsCertBary :=
  .rad 3078 (.spc (.rad 3061 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 3061 (.leaf 10) (.leaf 9)))
  (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P4_037_valid :
    checkCsCertBary 98 100 20000 7 32 17 3044 3112 cert098P4_037 = true := by
  decide

private def cert098P4_038 : CsCertBary :=
  .rad 3044 (.spc (.leaf 10) (.leaf 7) (.leaf 9)) (.spc (.leaf 10) (.leaf 8) (.leaf 9))

private lemma cert098P4_038_valid :
    checkCsCertBary 98 100 20000 6 17 8 2977 3112 cert098P4_038 = true := by
  decide

private def cert098P4_039 : CsCertBary :=
  .spc (.rad 3010 (.spc (.leaf 10) (.leaf 8) (.leaf 9)) (.spc (.leaf 10) (.leaf 8) (.leaf 9)))
  (.rad 3010 (.leaf 9) (.leaf 9)) (.rad 3010 (.leaf 10) (.leaf 10))

private lemma cert098P4_039_valid :
    checkCsCertBary 98 100 20000 6 16 9 2977 3044 cert098P4_039 = true := by
  decide

private def cert098P4_040 : CsCertBary :=
  .spc (.rad 3078 (.spc (.leaf 10) (.leaf 8) (.leaf 9)) (.spc (.leaf 10) (.leaf 8) (.leaf 9)))
  (.rad 3078 (.leaf 9) (.leaf 9)) (.rad 3078 (.leaf 10) (.leaf 10))

private lemma cert098P4_040_valid :
    checkCsCertBary 98 100 20000 6 16 9 3044 3112 cert098P4_040 = true := by
  decide

private def cert098P4_041 : CsCertBary :=
  .rad 3146 (.spc (.leaf 8) (.leaf 8) (.leaf 10)) (.spc (.leaf 9) (.leaf 9) (.leaf 9))

private lemma cert098P4_041_valid :
    checkCsCertBary 98 100 20000 7 32 16 3112 3180 cert098P4_041 = true := by
  decide

private def cert098P4_042 : CsCertBary :=
  .rad 3146 (.leaf 10) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma cert098P4_042_valid :
    checkCsCertBary 98 100 20000 7 33 16 3112 3180 cert098P4_042 = true := by
  decide

private def cert098P4_043 : CsCertBary :=
  .rad 3146 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P4_043_valid :
    checkCsCertBary 98 100 20000 7 32 17 3112 3180 cert098P4_043 = true := by
  decide

private def cert098P4_044 : CsCertBary :=
  .rad 3214 (.spc (.leaf 9) (.leaf 8) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P4_044_valid :
    checkCsCertBary 98 100 20000 7 32 16 3180 3248 cert098P4_044 = true := by
  decide

private def cert098P4_045 : CsCertBary :=
  .rad 3214 (.leaf 10) (.leaf 10)

private lemma cert098P4_045_valid :
    checkCsCertBary 98 100 20000 7 33 16 3180 3248 cert098P4_045 = true := by
  decide

private def cert098P4_046 : CsCertBary :=
  .rad 3214 (.spc (.leaf 10) (.leaf 9) (.leaf 10)) (.spc (.leaf 10) (.leaf 9) (.leaf 10))

private lemma cert098P4_046_valid :
    checkCsCertBary 98 100 20000 7 32 17 3180 3248 cert098P4_046 = true := by
  decide

private def cert098P4_047 : CsCertBary :=
  .rad 3180 (.spc (.leaf 9) (.leaf 7) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))

private lemma cert098P4_047_valid :
    checkCsCertBary 98 100 20000 6 17 8 3112 3248 cert098P4_047 = true := by
  decide

private def cert098P4_048 : CsCertBary :=
  .spc (.rad 3146 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 9)))
  (.rad 3146 (.leaf 9) (.leaf 9)) (.rad 3146 (.leaf 10) (.leaf 10))

private lemma cert098P4_048_valid :
    checkCsCertBary 98 100 20000 6 16 9 3112 3180 cert098P4_048 = true := by
  decide

private def cert098P4_049 : CsCertBary :=
  .spc (.rad 3214 (.spc (.leaf 10) (.leaf 9) (.leaf 9)) (.spc (.leaf 10) (.leaf 9) (.leaf 10)))
  (.rad 3214 (.leaf 9) (.leaf 9)) (.rad 3214 (.leaf 10) (.spc (.leaf 9) (.leaf 8) (.leaf 8)))

private lemma cert098P4_049_valid :
    checkCsCertBary 98 100 20000 6 16 9 3180 3248 cert098P4_049 = true := by
  decide

private def cert098P4_050 : CsCertBary :=
  .rad 3112 (.spc (.rad 3044 (.leaf 8) (.leaf 8)) (.leaf 6) (.leaf 8)) (.spc (.leaf 9) (.leaf 7)
  (.leaf 7))

private lemma cert098P4_050_valid :
    checkCsCertBary 98 100 20000 5 9 4 2977 3248 cert098P4_050 = true := by
  decide

private def cert098P4_051 : CsCertBary :=
  .spc (.rad 3044 (.spc (.leaf 9) (.leaf 7) (.leaf 7)) (.spc (.leaf 9) (.leaf 8) (.leaf 8)))
  (.leaf 9) (.leaf 9)

private lemma cert098P4_051_valid :
    checkCsCertBary 98 100 20000 5 8 5 2977 3112 cert098P4_051 = true := by
  decide

private def cert098P4_052 : CsCertBary :=
  .spc (.rad 3180 (.spc (.leaf 10) (.leaf 8) (.leaf 8)) (.spc (.leaf 10) (.leaf 8) (.leaf 8)))
  (.leaf 9) (.leaf 10)

private lemma cert098P4_052_valid :
    checkCsCertBary 98 100 20000 5 8 5 3112 3248 cert098P4_052 = true := by
  decide

private def cert098P4_053 : CsCertBary :=
  .rad 2977 (.spc (.rad 2841 (.spc (.leaf 6) (.leaf 7) (.leaf 6)) (.spc (.leaf 6) (.leaf 7) (.leaf
  7))) (.rad 2841 (.spc (.leaf 8) (.leaf 8) (.leaf 7)) (.spc (.leaf 7) (.leaf 8) (.leaf 7))) (.rad
  2841 (.leaf 8) (.leaf 9))) (.spc (.rad 3112 (.leaf 9) (.leaf 8)) (.rad 3112 (.spc (.leaf 6)
  (.leaf 7) (.leaf 6)) (.leaf 9)) (.rad 3112 (.spc (.leaf 6) (.leaf 6) (.leaf 6)) (.leaf 9)))

private lemma cert098P4_053_valid :
    checkCsCertBary 98 100 20000 4 5 2 2706 3248 cert098P4_053 = true := by
  decide

private def cert098P4_054 : CsCertBary :=
  .rad 2977 (.spc (.rad 2841 (.leaf 7) (.leaf 8)) (.leaf 8) (.leaf 5)) (.spc (.rad 3112 (.leaf 7)
  (.leaf 8)) (.leaf 8) (.leaf 6))

private lemma cert098P4_054_valid :
    checkCsCertBary 98 100 20000 4 4 3 2706 3248 cert098P4_054 = true := by
  decide

/-- Certified $0.98$ lower bound on cylinder `(L=3, a=2, b=1)` and
radius interval `[2706/20000, 3248/20000]`. -/
theorem csBound098_3_2_1_right : CsBoundBary 98 100 20000 3 2 1 2706 3248 :=
  (csBary_spc (csBary_rad 2977 (csBary_spc (csBary_rad 2841 (csBary_spc (csBary_rad 2773
  (csBary_spc (csBary_rad 2739 (csBary_leaf (by decide) (by decide) cert098P4_000_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_001_valid)) (csBary_leaf (by decide) (by decide)
  cert098P4_002_valid) (csBary_leaf (by decide) (by decide) cert098P4_003_valid)) (csBary_spc
  (csBary_rad 2807 (csBary_leaf (by decide) (by decide) cert098P4_004_valid) (csBary_spc
  (csBary_leaf (by decide) (by decide) cert098P4_005_valid) (csBary_leaf (by decide) (by decide)
  cert098P4_006_valid) (csBary_leaf (by decide) (by decide) cert098P4_007_valid))) (csBary_leaf
  (by decide) (by decide) cert098P4_008_valid) (csBary_leaf (by decide) (by decide)
  cert098P4_009_valid))) (csBary_leaf (by decide) (by decide) cert098P4_010_valid) (csBary_rad
  2773 (csBary_leaf (by decide) (by decide) cert098P4_011_valid) (csBary_leaf (by decide) (by
  decide) cert098P4_012_valid))) (csBary_spc (csBary_rad 2909 (csBary_spc (csBary_rad 2875
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P4_013_valid) (csBary_leaf (by decide)
  (by decide) cert098P4_014_valid) (csBary_leaf (by decide) (by decide) cert098P4_015_valid))
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P4_016_valid) (csBary_leaf (by decide)
  (by decide) cert098P4_017_valid) (csBary_leaf (by decide) (by decide) cert098P4_018_valid)))
  (csBary_leaf (by decide) (by decide) cert098P4_019_valid) (csBary_leaf (by decide) (by decide)
  cert098P4_020_valid)) (csBary_spc (csBary_rad 2943 (csBary_spc (csBary_leaf (by decide) (by
  decide) cert098P4_021_valid) (csBary_leaf (by decide) (by decide) cert098P4_022_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_023_valid)) (csBary_leaf (by decide) (by decide)
  cert098P4_024_valid)) (csBary_leaf (by decide) (by decide) cert098P4_025_valid) (csBary_leaf (by
  decide) (by decide) cert098P4_026_valid))) (csBary_leaf (by decide) (by decide)
  cert098P4_027_valid) (csBary_rad 2909 (csBary_leaf (by decide) (by decide) cert098P4_028_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_029_valid)))) (csBary_leaf (by decide) (by
  decide) cert098P4_030_valid) (csBary_leaf (by decide) (by decide) cert098P4_031_valid))
  (csBary_spc (csBary_rad 3112 (csBary_spc (csBary_rad 3044 (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P4_032_valid) (csBary_leaf (by decide) (by decide) cert098P4_033_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_034_valid)) (csBary_spc (csBary_leaf (by decide)
  (by decide) cert098P4_035_valid) (csBary_leaf (by decide) (by decide) cert098P4_036_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_037_valid))) (csBary_leaf (by decide) (by decide)
  cert098P4_038_valid) (csBary_rad 3044 (csBary_leaf (by decide) (by decide) cert098P4_039_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_040_valid))) (csBary_spc (csBary_rad 3180
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P4_041_valid) (csBary_leaf (by decide)
  (by decide) cert098P4_042_valid) (csBary_leaf (by decide) (by decide) cert098P4_043_valid))
  (csBary_spc (csBary_leaf (by decide) (by decide) cert098P4_044_valid) (csBary_leaf (by decide)
  (by decide) cert098P4_045_valid) (csBary_leaf (by decide) (by decide) cert098P4_046_valid)))
  (csBary_leaf (by decide) (by decide) cert098P4_047_valid) (csBary_rad 3180 (csBary_leaf (by
  decide) (by decide) cert098P4_048_valid) (csBary_leaf (by decide) (by decide)
  cert098P4_049_valid)))) (csBary_leaf (by decide) (by decide) cert098P4_050_valid) (csBary_rad
  3112 (csBary_leaf (by decide) (by decide) cert098P4_051_valid) (csBary_leaf (by decide) (by
  decide) cert098P4_052_valid)))) (csBary_leaf (by decide) (by decide) cert098P4_053_valid)
  (csBary_leaf (by decide) (by decide) cert098P4_054_valid))

end Papers.arxiv_2301_08298
