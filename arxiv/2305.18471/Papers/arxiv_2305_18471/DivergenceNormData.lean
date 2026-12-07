module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceCert

/-!
# Certificate Table and Quadtree Data for AdaGrad-Norm Divergence (Theorem 5)

Stores the `12 × 29` integer spline value table `normVint`, certification specification
`normSpec`, and the `12 × 32` affine quadtree certificate rows (`normRow0`–`normRow11`,
`normTrees`, `7,596` total leaves) for the AdaGrad-Norm divergence counterexample.
-/

public section

namespace Papers.arxiv_2305_18471

/-- Scaled (`S_V = 256000`) `12 × 29` integer spline lookup table for AdaGrad-Norm. -/
@[expose] def normVint : Array (Array ℤ) :=
  #[#[870191, 788928, 669413, 565050, 469689, 385495, 314236, 257093, 217503, 190217, 158610,
      109001, 64294, 31157, 12419, 8942, 20486, 45466, 80511, 121047, 164286, 213711, 273388,
      344462, 426072, 516165, 612566, 714587, 820274],
    #[864006, 750625, 642500, 532124, 433314, 348799, 279147, 224336, 183666, 156965, 130438,
      91929, 55151, 28179, 14101, 14914, 31261, 61746, 102568, 148348, 195070, 245717, 305123,
      374870, 454428, 543081, 637049, 736201, 840896],
    #[853489, 733157, 615999, 509695, 411232, 324955, 253389, 197490, 156385, 128663, 105699,
      76263, 46934, 25858, 16814, 22282, 43723, 80147, 127382, 179062, 229808, 281793, 340808,
      409157, 486028, 572741, 665595, 760345, 860911],
    #[831422, 711736, 597637, 487080, 386757, 299935, 229174, 175013, 135816, 105097, 84207,
      61675, 39548, 24113, 20088, 30432, 57040, 99483, 153666, 212089, 267598, 321266, 379778,
      446782, 521087, 604251, 696280, 789369, 866361],
    #[816632, 696281, 580516, 471680, 372961, 287343, 216791, 161624, 118337, 86453, 65824,
      48020, 32425, 22607, 23518, 38797, 70463, 118544, 179638, 246080, 307443, 363510, 421369,
      487248, 559610, 638631, 727414, 822613, 868830],
    #[806653, 688326, 573730, 465743, 367064, 280077, 206537, 146285, 102008, 73137, 51222,
      35508, 24889, 20645, 26443, 46580, 83498, 136525, 203670, 278583, 349184, 398003, 464910,
      528583, 600988, 676459, 760900, 844976, 872999],
    #[804746, 686136, 571640, 463134, 362564, 272345, 195426, 135860, 93868, 63769, 41379,
      25097, 17066, 17212, 27820, 52444, 94387, 153645, 224331, 307364, 359616, 415530, 480094,
      546792, 628238, 709124, 798274, 856926, 882496],
    #[804346, 685624, 570510, 460365, 357573, 266225, 191460, 134103, 90902, 59649, 35844,
      18648, 9487, 12175, 26270, 54666, 100347, 164895, 246157, 309710, 359550, 415253, 478383,
      549388, 633321, 722384, 805038, 858881, 882934],
    #[804226, 684997, 568770, 457729, 355883, 268705, 196479, 138203, 93815, 60813, 35096,
      15840, 5443, 6613, 21677, 51663, 98741, 164196, 247726, 300549, 347762, 401894, 463365,
      535690, 623151, 714521, 800972, 850099, 882810],
    #[803872, 684177, 568319, 460028, 364165, 279862, 207485, 148418, 102660, 67660, 39185,
      17181, 4406, 3586, 16894, 45882, 92032, 156243, 237072, 282692, 325993, 378098, 435084,
      508208, 594216, 691534, 782550, 837724, 882814],
    #[803807, 685740, 574265, 473107, 380188, 296655, 224247, 164531, 117548, 80130, 48267,
      22682, 6661, 2986, 13740, 40075, 82919, 142718, 216897, 258468, 295173, 343848, 394974,
      462977, 548413, 646187, 755855, 822883, 882566],
    #[806681, 695136, 590791, 492606, 401130, 318393, 246254, 186445, 138234, 98076, 62179,
      32234, 12111, 4853, 12234, 35044, 73660, 127156, 188233, 228390, 257863, 296381, 349554,
      422791, 511003, 609222, 714608, 809939, 880138]]

/-- Certification specification for the AdaGrad-Norm counterexample (`M² ≤ 12 / 25 < (log 2)²`). -/
@[expose] def normSpec : GlideCertSpec :=
  { Mh := 12
    Nh := 16
    S_V := 256000
    D_geom := 729
    k_s := 1566
    k_t := 972
    k_ss := 3364
    k_st := 2088
    k_tt := 1296
    Bht_int := 61705
    cd_int := 1165886469
    cd_err := 1204
    v_err := 1
    M2_num := 12
    M2_den := 25
    max_depth := 6 }

/-- Certified quadtree row `0` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow0 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q
      .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L
      .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L
      .L .L))),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q .L (.Q
      .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L
      .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L)]

/-- Certified quadtree row `1` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow1 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
      .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L
      .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
      .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L),
    (.Q .L (.Q .L .L .L .L) .L .L),
    (.Q .L .L .L .L)]

/-- Certified quadtree row `2` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow2 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L
      .L .L)),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L (.Q .L .L .L .L) .L),
    (.Q .L (.Q .L .L .L .L) .L .L),
    (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)),
    (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)),
    (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L (.Q .L .L .L
      .L)) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L
      .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) .L (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L)
      (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))
      (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L (.Q .L .L .L .L) .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L)]

/-- Certified quadtree row `3` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow3 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L
      (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) .L (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
      .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L)),
    (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L (.Q .L .L .L .L) .L .L),
    .L]

/-- Certified quadtree row `4` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow4 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L
      (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q
      .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
      .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L) (.Q (.Q .L
      .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L
      .L .L .L) .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L
      .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L
      (.Q .L .L .L .L) .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) .L (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L
      .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) .L .L),
    .L]

/-- Certified quadtree row `5` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow5 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L
      .L) .L)),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L (.Q .L .L
      .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q .L .L (.Q .L .L .L .L) .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)
      (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L
      .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      (.Q .L .L .L .L) .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L .L
      .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L
      (.Q .L .L .L .L) .L (.Q .L .L .L (.Q .L .L .L .L)))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) .L (.Q .L (.Q .L .L
      .L .L) .L (.Q .L .L .L .L))) (.Q .L .L (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L
      .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q
      .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) (.Q .L .L
      .L .L) (.Q .L .L .L .L)))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) .L .L) (.Q (.Q (.Q .L .L .L .L) (.Q
      .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) .L .L) (.Q .L .L (.Q .L .L
      .L .L) .L) (.Q .L .L .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L (.Q .L .L .L .L) .L .L)]

/-- Certified quadtree row `6` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow6 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L
      (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q
      .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L (.Q .L .L
      .L .L) .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
      .L .L)),
    (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L
      .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L))
      (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)]

/-- Certified quadtree row `7` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow7 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    .L,
    (.Q .L .L .L .L),
    (.Q .L .L .L (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L .L
      .L) (.Q .L .L .L .L)),
    (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L) (.Q (.Q .L
      .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L (.Q
      .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L
      .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)
      (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L (.Q
      .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)]

/-- Certified quadtree row `8` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow8 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
      .L .L)),
    (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L)
      (.Q .L .L .L .L) .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L
      .L .L))),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L (.Q .L .L .L .L)) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
      (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L
      .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q
      .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)]

/-- Certified quadtree row `9` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow9 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L
      (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L
      .L)))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) (.Q .L .L
      .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L
      .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L))
      (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L
      .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L
      .L)),
    (.Q (.Q (.Q (.Q .L .L .L .L) .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L
      (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L
      .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L
      (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q
      (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L)
      (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L
      .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)]

/-- Certified quadtree row `10` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow10 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) .L .L .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      .L) (.Q .L .L (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)) (.Q .L .L (.Q
      .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L
      .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) .L
      (.Q .L .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L)
      .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q
      (.Q .L .L .L .L) .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L)) (.Q .L .L
      .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)))),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L
      .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L))
      (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L
      .L) (.Q .L .L .L .L)) (.Q (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L
      .L) .L .L .L) (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
      (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
      .L)) (.Q .L .L (.Q .L .L .L .L) .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)]

/-- Certified quadtree row `11` (`32` cells for `t ∈ [-16 ht, 16 ht]`). -/
@[expose] def normRow11 : Array CertTree :=
  #[(.Q .L .L .L .L),
    (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q .L .L .L .L),
    (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
      .L .L)),
    (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L (.Q
      .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q .L .L (.Q .L .L (.Q .L .L .L
      .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L))),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L (.Q .L .L .L
      .L) .L) .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q (.Q (.Q .L .L .L .L) .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L
      (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) .L
      (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)))),
    (.Q (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L
      (.Q .L .L .L .L) .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L)
      .L) (.Q .L .L .L .L)),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)),
    (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L
      .L))),
    (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L)
      (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L)),
    (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
      .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
      .L) (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))),
    (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L (.Q .L .L .L .L)
      .L) (.Q .L .L .L .L)),
    (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)]

/-- Full `12 × 32` affine quadtree certificate grid for the AdaGrad-Norm counterexample. -/
@[expose] def normTrees : Array (Array CertTree) :=
  #[normRow0, normRow1, normRow2, normRow3, normRow4, normRow5,
    normRow6, normRow7, normRow8, normRow9, normRow10, normRow11]

end Papers.arxiv_2305_18471
