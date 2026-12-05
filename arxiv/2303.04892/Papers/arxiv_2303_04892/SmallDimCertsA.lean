module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892, DOI: https://doi.org/10.1137/23m1571903. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04892.CompletePivotingCert

import Mathlib.Tactic.NormNum

/-!
# Unconditional Small-Dimension Complete-Pivoting Certificates (`n = 12` to `n = 17`)

Explicit kernel-verified integer LU certificates establishing unconditional lower bounds on
`Matrix.growthFactorSup (Matrix.completePivotedSet n Set.univ)` over `ℝ` for dimensions
`n = 12, 13, 14, 15, 16, 17` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_04892

section Witness12

private def cp12DiagU : List ℤ :=
  [1006, 2002, 2003, 2072, 2245, 2982, 3056, 3124, 3124, 6106, 6123, 12226]

private def cp12L : List (List ℤ) :=
  [
    [1000],
    [998, 1000],
    [1000, 929, 1000],
    [995, 998, 830, 1000],
    [633, -35, -204, 402, 1000],
    [-990, -996, 4, -85, 490, 1000],
    [-911, -957, 42, -119, -423, 510, 1000],
    [1000, 990, 1000, 1000, -94, 59, 655, 1000],
    [989, 991, 997, 36, 94, 674, 741, 1000, 1000],
    [47, 524, -275, 766, 809, -22, -969, 66, 956, 1000],
    [1000, 0, 1, 130, 985, 972, -218, -820, 956, -8, 1000],
    [782, 799, 893, 908, 768, -77, 335, 0, 920, 965, -1000, 1000]
  ]

private def cp12Ut : List (List ℤ) :=
  [
    [1006],
    [-1000, 2002],
    [-940, -62, 2003],
    [173, -1173, -84, 2072],
    [-998, 1233, 615, -1626, 2245],
    [-413, 1412, -1898, 1577, -1710, 2982],
    [-1000, 1987, -1845, -456, 1511, -783, 3056],
    [998, -1988, 263, -228, 444, -231, -1726, 3124],
    [642, -1639, -79, 62, -1505, -1254, 29, -90, 3124],
    [1000, 2, -369, -1692, -1027, 2353, 93, 0, -3120, 6106],
    [-998, 972, 1095, -1885, 2242, -2284, 2864, 295, -3090, 6057, 6123],
    [-998, 1429, -1329, -330, -456, 1636, -1553, 3121, -3120, -136, 6104, 12226]
  ]

private lemma cp12_cert_valid :
    checkCPCert 12 1000 243 20 cp12DiagU cp12L cp12Ut = true := by
  decide

/-- Unconditional lower bound `12.15 < g[CP_12(ℝ)]`, proved under standard Lean axioms via an
explicit `12 × 12` integer LU certificate with exact growth ratio `12226/1006`. -/
theorem cp_lowerbound_12 :
    (12.15 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 12 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_cp_gt_of_checkCPCert 12 1000 243 20 cp12DiagU cp12L cp12Ut
    cp12_cert_valid
  norm_num at h ⊢
  exact h

end Witness12

section Witness13

private def cp13DiagU : List ℤ :=
  [1005, 2003, 2003, 2202, 2545, 2823, 3034, 3480, 3590, 3640, 6656, 6656, 13312]

private def cp13L : List (List ℤ) :=
  [
    [1000],
    [-1000, 1000],
    [41, -520, 1000],
    [-980, 79, 911, 1000],
    [741, -318, 344, 550, 1000],
    [1000, -100, 80, -469, 179, 1000],
    [-500, -179, -72, 387, 573, -584, 1000],
    [1000, -1000, 1000, -66, -474, -119, -624, 1000],
    [1000, -949, -51, 154, 153, -35, -350, 607, 1000],
    [1000, -948, 208, 305, 963, -240, 1000, -638, -770, 1000],
    [877, -939, 49, -691, 122, 629, 562, 246, 727, -1000, 1000],
    [-1000, 0, 906, 1000, 504, 223, -217, 470, 90, 829, -1000, 1000],
    [1000, 0, 0, 265, 1000, 955, -475, -723, 599, -949, -28, 1000, 1000]
  ]

private def cp13Ut : List (List ℤ) :=
  [
    [1005],
    [1000, 2003],
    [1000, 2000, 2003],
    [82, -543, -1286, 2202],
    [-958, 42, 1061, -2199, 2545],
    [-701, -1701, -1857, 2139, -1558, 2823],
    [1000, 860, -139, 2039, -2541, 1509, 3034],
    [569, 1553, -215, -369, 1349, 190, 1027, 3480],
    [1000, 1827, 1910, 95, -1117, -1725, 1558, -1838, 3590],
    [555, 1555, 1683, -2113, -334, -465, 414, -1778, 3589, 3640],
    [-1000, 0, -959, 894, 1579, 476, -2542, 237, 554, 3639, 6656],
    [953, 1953, -23, -199, -968, -1675, -513, 1031, -785, 2985, 6624, 6656],
    [-1000, 0, -199, 201, -301, 2164, 1846, 3478, 616, 3639, 0, -6656, 13312]
  ]

private lemma cp13_cert_valid :
    checkCPCert 13 1000 331 25 cp13DiagU cp13L cp13Ut = true := by
  decide

/-- Unconditional lower bound `13.24 < g[CP_13(ℝ)]`, proved under standard Lean axioms via an
explicit `13 × 13` integer LU certificate with exact growth ratio `13312/1005`. -/
theorem cp_lowerbound_13 :
    (13.24 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 13 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_cp_gt_of_checkCPCert 13 1000 331 25 cp13DiagU cp13L cp13Ut
    cp13_cert_valid
  norm_num at h ⊢
  exact h

end Witness13

section Witness14

private def cp14DiagU : List ℤ :=
  [1004, 1998, 1998, 2149, 2280, 2458, 2270, 3759, 3759, 3759, 3758, 7516, 7516, 15032]

private def cp14L : List (List ℤ) :=
  [
    [1000],
    [1000, 1000],
    [-838, 83, 1000],
    [-706, -697, -514, 1000],
    [945, 14, 41, -578, 1000],
    [-999, -1000, 7, 206, 191, 1000],
    [1000, -3, -1000, -140, 111, 88, 1000],
    [684, -160, -995, -113, -284, -934, -804, 1000],
    [775, -115, -998, -141, 621, 617, 1000, -783, 1000],
    [-691, 154, 994, -815, 484, 1000, 841, -1000, 741, 1000],
    [995, 995, -57, 123, 410, -351, 895, -997, 0, -530, 1000],
    [-999, -86, -82, 790, -1000, 47, -806, -12, 507, -223, -1000, 1000],
    [-1000, -86, -82, -142, 18, -2, 871, 0, 621, -176, -1000, 1000, 1000],
    [-782, -889, -198, 875, 209, 193, 779, -1000, 935, 899, -1000, 0, 1000, 1000]
  ]

private def cp14Ut : List (List ℤ) :=
  [
    [1004],
    [-995, 1998],
    [1000, -1890, 1998],
    [584, 222, 1126, 2149],
    [-1000, 965, -551, 562, 2280],
    [996, 0, 18, -287, -2108, 2458],
    [995, -1730, 1978, -486, -2278, -1214, 2270],
    [288, 708, 1183, 2145, 658, 1421, 2001, 3759],
    [996, 4, 1835, 934, 523, -140, -75, 2208, 3759],
    [-990, 1990, -1995, 352, 389, 125, -5, 272, -2047, 3759],
    [-432, -568, 685, 651, -236, -123, 243, 1974, 3571, 0, 3758],
    [995, -1995, 13, 319, 272, -158, 41, 12, -2041, 3758, 3758, 7516],
    [874, 122, -272, -357, -2023, 2456, -2187, 72, 0, -1, 3758, 0, 7516],
    [-995, 186, 150, -1496, 1067, 295, 1792, 3709, 0, 0, 3758, 7516, -7516, 15032]
  ]

private lemma cp14_cert_valid :
    checkCPCert 14 1000 1497 100 cp14DiagU cp14L cp14Ut = true := by
  decide

/-- Unconditional lower bound `14.97 < g[CP_14(ℝ)]`, proved under standard Lean axioms via an
explicit `14 × 14` integer LU certificate with exact growth ratio `15032/1004`. -/
theorem cp_lowerbound_14 :
    (14.97 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 14 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_cp_gt_of_checkCPCert 14 1000 1497 100 cp14DiagU cp14L cp14Ut
    cp14_cert_valid
  norm_num at h ⊢
  exact h

end Witness14

section Witness15

private def cp15DiagU : List ℤ :=
  [1009, 2009, 2009, 2084, 2459, 2677, 2906, 2981, 3823, 3920, 3986, 3986, 7789, 7789, 15577]

private def cp15L : List (List ℤ) :=
  [
    [1000],
    [-1000, 1000],
    [27, -514, 1000],
    [929, -497, 385, 1000],
    [913, -903, 471, 836, 1000],
    [917, 41, 0, -40, 293, 1000],
    [1000, -973, -27, 490, 77, -856, 1000],
    [1000, 0, 0, 0, 314, 1000, -672, 1000],
    [866, -644, 711, 811, 834, -65, -256, 918, 1000],
    [1000, -82, 82, 979, -260, -679, 514, -247, 491, 1000],
    [-343, -206, 715, 448, 671, 573, -985, 996, 342, -754, 1000],
    [995, -997, 231, 196, 884, 117, 824, -160, -543, 217, -1000, 1000],
    [74, -537, 1000, -262, -58, 267, -788, 1000, 954, 37, -416, -956, 1000],
    [1000, 0, -877, 802, -468, -138, -238, 998, -47, 23, -39, 1000, -999, 1000],
    [1000, -1000, 0, 963, 1000, 413, -371, 272, 364, 751, 38, 985, 0, -1000, 1000]
  ]

private def cp15Ut : List (List ℤ) :=
  [
    [1009],
    [1000, 2009],
    [1000, 2000, 2009],
    [-1000, 0, -382, 2084],
    [229, 1229, -339, -471, 2459],
    [-1000, -1923, -492, 1162, -2147, 2677],
    [-1000, -79, 987, 1510, -1451, 2406, 2906],
    [-1000, 0, 87, -104, -40, 988, 2902, 2981],
    [-714, -859, -1422, -22, -436, 1818, 1559, -919, 3823],
    [-993, 7, 1031, -471, -115, -75, 204, 2240, -2399, 3920],
    [220, -752, 563, -1796, -198, 775, 1622, 1157, -1051, 2871, 3986],
    [1000, 446, 1202, -1187, -1084, 289, -621, -2366, 3465, -2953, 0, 3986],
    [1000, 2000, 0, 1066, -998, -1665, 74, 936, -1557, -1310, 1588, 3983, 7789],
    [424, -477, -1246, -1151, 1623, 109, -1389, -2976, 1173, 1664, 3751, 3864, 7675, 7789],
    [1000, 2000, 1788, -471, 1445, -443, 1735, -845, -1481, -1818, -342, -3864, 148, 7789,
      15577]
  ]

private lemma cp15_cert_valid :
    checkCPCert 15 1000 1543 100 cp15DiagU cp15L cp15Ut = true := by
  decide

/-- Unconditional lower bound `15.43 < g[CP_15(ℝ)]`, proved under standard Lean axioms via an
explicit `15 × 15` integer LU certificate with exact growth ratio `15577/1009`. -/
theorem cp_lowerbound_15 :
    (15.43 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 15 (Set.univ : Set ℝ)) := by
  have h := growthFactorSup_cp_gt_of_checkCPCert 15 1000 1543 100 cp15DiagU cp15L cp15Ut
    cp15_cert_valid
  norm_num at h ⊢
  exact h

end Witness15

section Witness16

private def cp16DiagU : List ℤ :=
  [1010, 2009, 2009, 2040, 2442, 2501, 2616, 2616, 2573, 4401, 4531, 4584, 4517, 8956, 8956,
    17911]

private def cp16L1 : List (List ℤ) :=
  [
    [1000],
    [1000, 1000],
    [-1000, -1000, 1000],
    [561, -121, -386, 1000],
    [-915, -544, -122, -522, 1000],
    [-359, 302, -264, -500, -119, 1000],
    [1000, 290, -501, 78, -250, -402, 1000],
    [287, 85, 379, -425, 7, -241, -266, 1000],
    [1000, 742, 149, -559, 377, 90, -446, 956, 1000],
    [-1000, -269, -423, -461, 1000, 724, -1000, -73, -878, 1000]
  ]

private def cp16L2 : List (List ℤ) :=
  [
    [895, -53, 601, -343, -466, -117, 102, 797, 898, -1000, 1000],
    [1000, 1000, -1000, -110, 372, -81, 628, -6, 755, -11, -791, 1000],
    [-895, -948, 978, -659, 648, -661, 297, -84, -756, 840, -1000, 672, 1000],
    [288, -356, 127, 790, 41, -986, -77, 665, 1000, -114, -779, -26, 1000, 1000],
    [1000, 0, -422, 1000, 100, -169, 243, -791, 731, -936, -34, 833, 985, 992, 1000],
    [1000, 1000, 0, 337, -804, -690, -70, -44, 895, 40, 12, 429, -985, 0, 1000, 1000]
  ]

private def cp16L : List (List ℤ) :=
  cp16L1 ++ cp16L2

private def cp16Ut : List (List ℤ) :=
  [
    [1010],
    [-1000, 2009],
    [-157, 1157, 2009],
    [-990, 1303, 1089, 2040],
    [-143, 1143, 1386, 1484, 2442],
    [1000, -146, 1765, 1103, 628, 2501],
    [-1000, 1944, 1944, 1456, 1683, 1303, 2616],
    [-1000, 1375, 739, 2013, 903, 1533, 2212, 2616],
    [-986, -14, 0, -449, -144, 409, 153, -767, 2573],
    [1000, -2000, 0, 197, -1070, 1935, 1075, -274, 2564, 4401],
    [-624, 1073, 1449, 2039, 2254, 121, 2493, 81, 1923, 4063, 4531],
    [-1000, 75, 5, 1572, -1053, 830, 194, 2206, -879, 782, 1836, 4584],
    [-1000, 1929, -71, -233, -997, -196, 1095, -699, 1998, 4319, 4440, -313, 4517],
    [-104, 1104, 2000, -36, 1223, 1284, 2610, 1156, -2553, 322, 97, 22, -4443, 8956],
    [-757, -75, -1833, 708, 412, 670, 890, 2615, 115, -1428, -2417, -4578, 4512, -8955, 8956],
    [502, 498, 0, 779, 2137, 1673, -501, -599, -2043, -3693, 706, 13, 4512, 0, -8955, 17911]
  ]

private lemma cp16_header_valid :
    checkCPHeader 16 1000 1773 100 cp16DiagU cp16L cp16Ut = true := by
  decide

private lemma cp16_suffix1_valid :
    checkAllSuffix (makeBounds (1000 : ℤ).natAbs cp16DiagU) cp16L1 cp16Ut = true := by
  decide

private lemma cp16_suffix2_valid :
    checkAllSuffix (makeBounds (1000 : ℤ).natAbs cp16DiagU) cp16L2 cp16Ut = true := by
  decide

/-- Unconditional lower bound `17.73 < g[CP_16(ℝ)]`, proved under standard Lean axioms via an
explicit `16 × 16` integer LU certificate with exact growth ratio `17911/1010`. -/
theorem cp_lowerbound_16 :
    (17.73 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 16 (Set.univ : Set ℝ)) := by
  have hsuf : checkAllSuffix (makeBounds (1000 : ℤ).natAbs cp16DiagU) cp16L cp16Ut = true := by
    simp only [cp16L, checkAllSuffix_append, cp16_suffix1_valid, cp16_suffix2_valid,
      Bool.and_true]
  have h := growthFactorSup_cp_gt_of_header_and_suffix 16 1000 1773 100 cp16DiagU cp16L cp16Ut
    cp16_header_valid hsuf
  norm_num at h ⊢
  exact h

end Witness16

section Witness17

private def cp17DiagU : List ℤ :=
  [1009, 2008, 2008, 2030, 2209, 2719, 2639, 2707, 2877, 3212, 4326, 4724, 4871, 4881, 9008,
    9405, 18389]

private def cp17L1 : List (List ℤ) :=
  [
    [1000],
    [1000, 1000],
    [-1000, -569, 1000],
    [1000, 610, -1000, 1000],
    [942, -29, -971, -171, 1000],
    [-194, 294, 85, -449, 559, 1000],
    [732, 565, 134, -218, -412, 58, 1000],
    [564, 570, -782, -82, 418, 91, 369, 1000],
    [-1000, -655, 1000, -34, -874, -809, 429, -151, 1000],
    [-1000, -1000, 206, 131, 345, 130, -998, -911, 360, 1000],
    [1000, 0, -19, 395, 289, 140, 115, 336, 379, 571, 1000]
  ]

private def cp17L2 : List (List ℤ) :=
  [
    [1000, 875, -1000, 1000, 242, 484, 54, 988, 325, -384, 466, 1000],
    [-919, 41, -41, 487, -684, 134, -363, 291, 256, -250, 566, 905, 1000],
    [961, 981, 19, 533, 143, -117, -456, -536, 447, -348, 333, 75, -243, 1000],
    [-1000, -48, 1000, -850, 386, 997, 844, 173, 577, -563, 394, 1000, 1000, -1000, 1000],
    [-1000, 0, 19, 170, 350, -13, -41, 698, -246, -1000, -987, 651, -814, 1000, 55, 1000],
    [-794, -515, -100, 357, -557, -861, 25, -524, 1000, 1000, 722, 364, 21, 977, -950, -1000,
      1000]
  ]

private def cp17L : List (List ℤ) :=
  cp17L1 ++ cp17L2

private def cp17Ut : List (List ℤ) :=
  [
    [1009],
    [-1000, 2008],
    [1000, 0, 2008],
    [-67, -540, 626, 2030],
    [-32, 138, 1018, 1051, 2209],
    [659, -1622, 101, 865, -1302, 2719],
    [-299, -698, -62, 1663, 1484, -655, 2639],
    [665, -736, 966, -250, -752, -427, -1539, 2707],
    [639, -42, -385, -1998, -497, 401, -2056, 1128, 2877],
    [-1000, 2000, 1138, 337, 1162, -379, 809, 592, -1365, 3212],
    [-1000, 79, -109, -158, 1811, -2292, 547, -1329, -2550, -1954, 4326],
    [1000, 0, 1193, -807, -183, -1166, -76, -486, -2364, 2405, -1267, 4724],
    [322, 678, 1261, 1526, 2201, -1791, -445, 950, 1366, 944, -3612, -1162, 4871],
    [1000, -2000, 542, 1035, 703, 1808, 1736, 986, -336, 118, -1437, -2033, 4866, 4881],
    [-655, 26, -1641, -46, -1982, 92, 853, 574, -1239, 3206, 550, -761, 73, 4214, 9008],
    [-656, 1656, -573, -1409, 869, -685, 711, -2700, 1447, -280, 2482, 403, 515, -4035, -8912,
      9405],
    [937, 63, -27, -3, -1907, 2232, -2634, -21, 1269, -2729, 1691, -4719, -389, -4458, 419,
      8984, 18389]
  ]

private lemma cp17_header_valid :
    checkCPHeader 17 1000 911 50 cp17DiagU cp17L cp17Ut = true := by
  decide

private lemma cp17_suffix1_valid :
    checkAllSuffix (makeBounds (1000 : ℤ).natAbs cp17DiagU) cp17L1 cp17Ut = true := by
  decide

private lemma cp17_suffix2_valid :
    checkAllSuffix (makeBounds (1000 : ℤ).natAbs cp17DiagU) cp17L2 cp17Ut = true := by
  decide

/-- Unconditional lower bound `18.22 < g[CP_17(ℝ)]`, proved under standard Lean axioms via an
explicit `17 × 17` integer LU certificate with exact growth ratio `18389/1009`. -/
theorem cp_lowerbound_17 :
    (18.22 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 17 (Set.univ : Set ℝ)) := by
  have hsuf : checkAllSuffix (makeBounds (1000 : ℤ).natAbs cp17DiagU) cp17L cp17Ut = true := by
    simp only [cp17L, checkAllSuffix_append, cp17_suffix1_valid, cp17_suffix2_valid,
      Bool.and_true]
  have h := growthFactorSup_cp_gt_of_header_and_suffix 17 1000 911 50 cp17DiagU cp17L cp17Ut
    cp17_header_valid hsuf
  norm_num at h ⊢
  exact h

end Witness17

end Papers.arxiv_2303_04892
