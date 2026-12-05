module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kajal Das, "On Ahn-Hendrey-Kim-Oum question
   for twin-width of graphs with 6 vertices", arXiv:2309.05297,
   https://arxiv.org/abs/2309.05297. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05297.Section4.Graphs
public import Papers.arxiv_2309_05297.Section4.ClassificationFin5

/-!
# Classification of Connected Six-Vertex Graphs

Proves that every connected simple graph on `Fin 6` is isomorphic to one of the `112` connected
`6`-vertex graphs `paperGraph k` (`k : Fin 112`) enumerated in Section 4 of Kajal Das, *On
Ahn-Hendrey-Kim-Oum question for twin-width of graphs with 6 vertices* (`arXiv:2309.05297`),
under standard Lean axioms.

## Main declarations

- `not_connected_of_cut`: cut-based disconnectedness witness soundness on `Fin 6`.
- `checkExt6`, `checkExt6_sound`: verified extension certificate checker from `Fin 5` (`canon5`)
  to `Fin 6` (`paperGraph` or disconnectedness cut).
- `checkExt6_all`: verification of all `34 × 32` extensions via `34` separate `Fin 32` checks.
- `connected_fin6_iso_paperGraph`: every connected `SimpleGraph (Fin 6)` is isomorphic to
  `paperGraph k` for some `k : Fin 112`.

## Source correspondence

- Section 4 (`arXiv:2309.05297`): exhaustive classification of connected `6`-vertex graphs into
  the `112` isomorphism types.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-- If `cut : Fin 6 → Bool` takes at least two values and is constant along every edge of `G`,
then `G` is not connected. -/
theorem not_connected_of_cut (G : SimpleGraph (Fin 6)) (cut : Fin 6 → Bool)
    (hne : ∃ x : Fin 6, cut x ≠ cut 0)
    (hcut : ∀ u v : Fin 6, u.1 < v.1 → G.Adj u v → cut u = cut v) :
    ¬ G.Connected := by
  have hAdj : ∀ u v : Fin 6, G.Adj u v → cut u = cut v := by
    intro u v huv
    rcases Nat.lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact hcut u v hlt huv
    · exact congrArg cut (Fin.ext heq)
    · exact (hcut v u hgt ((G.adj_comm _ _).mp huv)).symm
  have hWalk : ∀ {u v : Fin 6}, G.Walk u v → cut u = cut v := by
    intro u v w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hAdj _ _ hadj).trans ih
  intro hConn
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w⟩ := hConn.preconnected 0 x
  exact hx (hWalk w).symm

/-- Compact certificate table (`34 × 32`) encoding disconnectedness cuts (`< 64`) and
isomorphism witnesses (`64 + k + 112 * base6_perm`) for all `1`-vertex extensions of `canon5`. -/
def cert5to6Row (i : Fin 34) : List ℕ :=
  match i.1 with
  | 0 => [1, 33, 1, 35, 1, 37, 1, 39, 1, 41, 1, 43, 1, 45, 1, 47, 1, 49, 1, 51, 1, 53, 1, 55, 1, 57,
    1, 59, 1, 61, 1, 836250]
  | 1 => [3, 35, 35, 35, 3, 39, 39, 39, 3, 43, 43, 43, 3, 47, 47, 47, 3, 51, 51, 51, 3, 55, 55, 55,
    3, 59, 59, 59, 3, 2205451, 2204891, 836237]
  | 2 => [7, 39, 39, 39, 39, 39, 39, 39, 7, 47, 47, 47, 47, 47, 47, 47, 7, 55, 55, 55, 55, 55, 55,
    55, 7, 3439692, 1184014, 2566638, 1177294, 2576718, 337284, 337258]
  | 3 => [15, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 15, 4286411, 4260094,
    1010398, 4270174, 1007038, 3356246, 3356219, 4290334, 966718, 3436886, 3436859, 3443606,
    3443579, 4286393, 1009799]
  | 4 => [31, 5016650, 4817291, 2577277, 4830731, 2570557, 3820484, 3820458, 4891211, 2510077,
    3901124, 3901098, 3907844, 3907818, 2544793, 2751399, 5012171, 2026237, 4264004, 4263978,
    4270724, 4270698, 2302873, 3356199, 4290884, 4290858, 2222233, 3436839, 2205433, 3443559,
    3439656, 3439620]
  | 5 => [7, 39, 39, 39, 39, 39, 39, 39, 7, 47, 47, 47, 47, 47, 47, 47, 7, 55, 55, 55, 55, 55, 55,
    55, 7, 3439682, 3440802, 334461, 3444162, 337821, 337261, 337796]
  | 6 => [3, 35, 35, 35, 3, 47, 47, 47, 3, 47, 47, 47, 3, 47, 47, 47, 3, 51, 51, 51, 3, 2294493,
    2295053, 816080, 3, 2314653, 2315213, 836240, 3, 780800, 781360, 284622]
  | 7 => [15, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 15, 4948333, 5009373,
    2577279, 4222575, 1007041, 3440805, 1009820, 4283615, 3379205, 965601, 990220, 3403848, 2504468,
    2547028, 3403801]
  | 8 => [15, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 15, 4048960, 4223121,
    2485980, 4219761, 2482620, 3443583, 3443557, 4286403, 1982546, 1610710, 1661642, 1607350,
    1648202, 4246047, 942576]
  | 9 => [7, 39, 39, 39, 39, 39, 39, 39, 7, 3443614, 3436895, 2566641, 3443615, 2576721, 2577287,
    2577264, 7, 3322654, 3315935, 2445681, 3322655, 2455761, 2456327, 2456304, 7, 1910322, 1909763,
    828946, 1903043, 835666, 337271, 337244]
  | 10 => [31, 3365771, 4961772, 2750878, 3577453, 2305120, 1695845, 3356220, 3617773, 2224480,
    1615205, 3436860, 805447, 805424, 3389834, 2721160, 4985854, 4989764, 1009842, 4989741, 284088,
    3617748, 4041670, 3322602, 263928, 3577428, 3940870, 3262122, 5013276, 4605009, 3001174,
    3617703]
  | 11 => [31, 5016637, 835678, 4683978, 828958, 4687338, 3820461, 4687316, 3444160, 4610062,
    765108, 1661641, 768468, 828361, 2504447, 2684176, 3323200, 4972942, 281268, 1298761, 284628,
    707401, 2020607, 2926096, 4290871, 4290844, 4944374, 2541383, 4941014, 2544743, 3379152,
    4842964]
  | 12 => [15, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 15, 4222567, 4283607,
    3345589, 4290327, 3355669, 4270714, 4270686, 4270727, 4290314, 3393749, 4290286, 3403829,
    4283566, 4222526, 2577221]
  | 13 => [15, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 15, 4286384, 4287504,
    4461640, 4219745, 2568843, 2570523, 979537, 4260065, 2508363, 2510043, 939217, 4287488, 4287462,
    4286342, 3245282]
  | 14 => [31, 3214573, 2484894, 3355681, 1870014, 2740801, 4222566, 2577263, 4457775, 3355687,
    1614643, 3355665, 4222568, 4222549, 2547030, 3443563, 4948335, 2740807, 3611048, 3611029,
    1003123, 2740785, 2315190, 3315883, 3262729, 3379195, 3262712, 3007330, 3007352, 3262690,
    2218291, 2218266]
  | 15 => [31, 4464478, 4948878, 4219739, 5016639, 4223100, 3617740, 2566597, 4464481, 4610066,
    1610708, 831722, 768469, 828363, 3389806, 4460497, 4948881, 1007028, 4971826, 711882, 284069,
    3025246, 707963, 4945457, 4945512, 4286371, 4045571, 2557065, 4041655, 3751549, 4235949,
    4041605]
  | 16 => [31, 2368964, 4598885, 2740788, 4608965, 2750868, 1876154, 424606, 4464487, 2368951,
    4598875, 4605010, 4608955, 4598290, 3907817, 4604988, 4807766, 3028633, 3315910, 3028607,
    3322630, 3025247, 1876128, 424582, 4270716, 1661654, 1294855, 3028589, 1284775, 3025229,
    2368913, 2863368]
  | 17 => [31, 2022858, 4461659, 4461639, 4461660, 2568841, 4260042, 4421296, 4421340, 2508361,
    4219722, 4461616, 2544766, 4286341, 2544742, 4984642, 5012144, 2022844, 979569, 1005863,
    1261810, 3963786, 2010509, 2299445, 1181170, 4044426, 1909709, 2198645, 281233, 4984648,
    3443532, 4984634]
  | 18 => [31, 4722073, 4841354, 2565494, 4854794, 2568854, 2456297, 3530353, 4895114, 2508374,
    2415977, 3610993, 2402537, 3617713, 3907795, 3443535, 5012153, 4891176, 2275414, 4044432,
    2278774, 4041072, 3820433, 574092, 2218294, 3940272, 3901073, 553932, 3907793, 543852, 2863375,
    2456239]
  | 19 => [31, 832839, 831719, 4961700, 651400, 804263, 805383, 1358644, 711880, 763943, 765063,
    1318324, 1503708, 1503688, 1502568, 1503674, 832840, 280103, 281223, 955444, 1261788, 1261768,
    1260648, 1261754, 1181148, 1181128, 1180008, 1181114, 4985775, 4286319, 4287439, 4985749]
  | 20 => [15, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 15, 1300438, 1298758,
    3365698, 1285318, 3379138, 3380258, 2200323, 1184518, 3439618, 3440738, 2301123, 3444098,
    2314563, 2315123, 3444073]
  | 21 => [7, 39, 39, 39, 39, 39, 39, 39, 7, 3439683, 3440803, 2566625, 3444163, 2576705, 2577265,
    337798, 7, 3318723, 3319843, 2445665, 3323203, 2455745, 2456305, 216838, 7, 3439667, 3440787,
    334445, 3444147, 337805, 337245, 337779]
  | 22 => [31, 4895680, 835681, 3439664, 828961, 3436304, 835665, 4687318, 5012162, 2829266, 765110,
    1661643, 768470, 1648203, 3443568, 4286338, 5012163, 5016631, 4219752, 213490, 4223112, 216850,
    4517652, 3323144, 5012147, 5016605, 2950213, 2950187, 2946853, 2946827, 3443551, 831687]
  | 23 => [31, 832860, 831740, 3554440, 1987581, 2568842, 2570522, 1846417, 5013263, 4218603,
    4219723, 1611778, 1663327, 3403782, 3403222, 4800963, 4945505, 1987570, 1986450, 1987548,
    1987565, 1297067, 4260027, 3030806, 1007012, 3262670, 3262110, 1177209, 4247151, 3403770,
    3403210, 4972875]
  | 24 => [31, 2026196, 4985797, 1881136, 4995877, 1877776, 3554417, 2343682, 5016037, 1837456,
    3614897, 2444482, 3618257, 2447842, 573523, 4262233, 2026198, 2026179, 4263944, 4263927,
    4270664, 4270647, 2926089, 3226235, 4290824, 4290807, 3026889, 3246395, 3040329, 3243035,
    4286317, 4290788]
  | 25 => [31, 1707022, 1707026, 4683964, 1703666, 4687324, 3820445, 4687299, 1377746, 4895644,
    4891171, 4891146, 4887811, 4887786, 1701951, 3444087, 1256786, 5016604, 5012131, 5012106,
    5008771, 5008746, 1580991, 3323127, 4290845, 5016579, 1184511, 2950167, 1181151, 2946807,
    4842974, 3439596]
  | 26 => [31, 4396728, 4457768, 2566632, 4948328, 2455752, 3262156, 3651332, 4724328, 3323196,
    2415992, 3751572, 2881916, 543895, 767895, 674910, 4855368, 3440796, 3379196, 674935, 2281592,
    4242132, 277335, 543870, 2218312, 216295, 4263972, 767870, 3907812, 277310, 216270, 674891]
  | 27 => [31, 4393908, 4513748, 3640689, 4393909, 3697810, 3820450, 2449544, 4393910, 3439651,
    3614934, 216829, 3444135, 1582670, 4517633, 4718649, 4513750, 4218614, 3319811, 337229, 3322615,
    4397233, 1701950, 4841289, 2224453, 1910271, 1788751, 216810, 5016594, 1377693, 831693, 1237678]
  | 28 => [31, 4746121, 4984682, 4433063, 4746122, 4799303, 4895625, 565685, 4984683, 2858346,
    2510027, 2510007, 1661629, 2367208, 1661610, 2359355, 4746123, 3238026, 1285309, 1987528,
    2022827, 2022807, 1285290, 1986395, 4048910, 4048891, 3262653, 4659838, 3007293, 3577918,
    4799281, 4799270]
  | 29 => [31, 4722046, 4724286, 3680988, 4566367, 4564669, 4566349, 370809, 4606687, 4604989,
    4606669, 330489, 4583152, 4287452, 4286332, 3444077, 5013248, 1006993, 1005873, 4260015,
    4972911, 2281533, 5008733, 3030800, 5013231, 2221053, 4948253, 2950160, 3040894, 2314561,
    2315121, 715191]
  | 30 => [31, 429616, 428496, 2931124, 636817, 3347765, 3349445, 2330234, 616657, 3388085, 3389765,
    2350394, 2546966, 1502555, 1503675, 3393668, 4817218, 4989687, 4988007, 4961676, 2185209,
    2200318, 2198638, 2185190, 2205369, 2301118, 2299438, 2205350, 2546960, 4989671, 4987991,
    4287426]
  | 31 => [31, 5012101, 4724262, 3680968, 4855302, 3818728, 4566330, 385918, 4895622, 3899368,
    4606650, 426238, 5013212, 4887759, 2751361, 2456231, 5013222, 4258888, 4895612, 5012079,
    4855290, 674878, 3349441, 2570471, 4895610, 715198, 3389761, 2509991, 3040321, 2022791, 3323112,
    5012067]
  | 32 => [31, 3795202, 3796322, 3781754, 3789602, 3795194, 3796314, 3796309, 2684163, 3710075,
    3712875, 2669030, 3722955, 2682470, 2684150, 3380226, 2926083, 3951995, 3954795, 2910950,
    3964875, 2924390, 2926070, 2896386, 4996397, 4290791, 4290231, 3946947, 4283511, 3963747,
    3964867, 4948785]
  | 33 => [31, 4987993, 4989673, 4845188, 4996393, 4855268, 4854708, 4831746, 5016553, 4895588,
    4895028, 4892226, 4888308, 4895586, 4895026, 3618225, 4895593, 5016548, 5015988, 5013186,
    5009268, 5016546, 5015986, 4223025, 4948788, 4996386, 4995826, 4283505, 4985746, 4290225,
    4290785, 5016544]
  | _ => []

/-- Certificate checker for extending `canon5 i` by vertex `5` with adjacency bitmask `mask`.
Entries `< 64` encode a `6`-bit vertex bipartition witnessing disconnectedness; entries `≥ 64`
encode `64 + k + 112 * base6_perm` witnessing `extendFin5 (canon5 i) mask ≃g paperGraph k`. -/
def checkExt6 (i : Fin 34) (mask : Fin 32) : Bool :=
  let entry := (cert5to6Row i).getD mask.1 0
  if entry < 64 then
    let cut : Fin 6 → Bool := fun x ↦ entry.testBit x.1
    ((List.finRange 6).any fun x ↦ cut x != cut 0) &&
      ((List.finRange 6).all fun u ↦
        (List.finRange 6).all fun v ↦
          if u.1 < v.1 && extendAdj 5 (canon5Adj i) mask.1 u v then cut u == cut v else true)
  else
    let rem := entry - 64
    let k : Fin 112 := ⟨rem % 112, Nat.mod_lt _ (by decide)⟩
    let f := decodePerm 6 (rem / 112)
    isPermFin 6 f && preservesAdjFin 6 (extendAdj 5 (canon5Adj i) mask.1) (paperAdj k) f

/-- Soundness of `checkExt6`: if `checkExt6 i mask = true` and `extendFin5 (canon5 i) mask` is
connected, then it is isomorphic to `paperGraph k` for some `k : Fin 112`. -/
theorem checkExt6_sound (i : Fin 34) (mask : Fin 32)
    (hcheck : checkExt6 i mask = true)
    (hconn : (extendFin5 (canon5 i) mask).Connected) :
    ∃ k : Fin 112, Nonempty (extendFin5 (canon5 i) mask ≃g paperGraph k) := by
  dsimp only [checkExt6] at hcheck
  split_ifs at hcheck
  · rw [Bool.and_eq_true] at hcheck
    let cut : Fin 6 → Bool := fun x ↦ ((cert5to6Row i).getD mask.1 0).testBit x.1
    have hne : ∃ x : Fin 6, cut x ≠ cut 0 := by
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hcheck.1
      exact ⟨x, bne_iff_ne.mp hx⟩
    have hadj : ∀ u v : Fin 6, u.1 < v.1 →
        (extendFin5 (canon5 i) mask).Adj u v → cut u = cut v := by
      intro u v huv hadjUv
      have hadjBool : extendAdj 5 (canon5Adj i) mask.1 u v = true :=
        (extendFin5_adj_of (canon5_adj i) mask u v).mp hadjUv
      have hu := List.all_eq_true.mp hcheck.2 u (List.mem_finRange u)
      have hv := List.all_eq_true.mp hu v (List.mem_finRange v)
      simpa [cut, huv, hadjBool] using hv
    exact False.elim (not_connected_of_cut (extendFin5 (canon5 i) mask) cut hne hadj hconn)
  · rw [Bool.and_eq_true] at hcheck
    let rem := (cert5to6Row i).getD mask.1 0 - 64
    let k : Fin 112 := ⟨rem % 112, Nat.mod_lt _ (by decide)⟩
    refine ⟨k, iso_of_permCheck (extendFin5 (canon5 i) mask) (paperGraph k)
      (extendAdj 5 (canon5Adj i) mask.1) (paperAdj k)
      (extendFin5_adj_of (canon5_adj i) mask) (paperGraph_adj k)
      (decodePerm 6 (rem / 112)) hcheck.1 hcheck.2⟩

private theorem checkExt6_0 : ∀ mask : Fin 32, checkExt6 0 mask = true := by decide
private theorem checkExt6_1 : ∀ mask : Fin 32, checkExt6 1 mask = true := by decide
private theorem checkExt6_2 : ∀ mask : Fin 32, checkExt6 2 mask = true := by decide
private theorem checkExt6_3 : ∀ mask : Fin 32, checkExt6 3 mask = true := by decide
private theorem checkExt6_4 : ∀ mask : Fin 32, checkExt6 4 mask = true := by decide
private theorem checkExt6_5 : ∀ mask : Fin 32, checkExt6 5 mask = true := by decide
private theorem checkExt6_6 : ∀ mask : Fin 32, checkExt6 6 mask = true := by decide
private theorem checkExt6_7 : ∀ mask : Fin 32, checkExt6 7 mask = true := by decide
private theorem checkExt6_8 : ∀ mask : Fin 32, checkExt6 8 mask = true := by decide
private theorem checkExt6_9 : ∀ mask : Fin 32, checkExt6 9 mask = true := by decide
private theorem checkExt6_10 : ∀ mask : Fin 32, checkExt6 10 mask = true := by decide
private theorem checkExt6_11 : ∀ mask : Fin 32, checkExt6 11 mask = true := by decide
private theorem checkExt6_12 : ∀ mask : Fin 32, checkExt6 12 mask = true := by decide
private theorem checkExt6_13 : ∀ mask : Fin 32, checkExt6 13 mask = true := by decide
private theorem checkExt6_14 : ∀ mask : Fin 32, checkExt6 14 mask = true := by decide
private theorem checkExt6_15 : ∀ mask : Fin 32, checkExt6 15 mask = true := by decide
private theorem checkExt6_16 : ∀ mask : Fin 32, checkExt6 16 mask = true := by decide
private theorem checkExt6_17 : ∀ mask : Fin 32, checkExt6 17 mask = true := by decide
private theorem checkExt6_18 : ∀ mask : Fin 32, checkExt6 18 mask = true := by decide
private theorem checkExt6_19 : ∀ mask : Fin 32, checkExt6 19 mask = true := by decide
private theorem checkExt6_20 : ∀ mask : Fin 32, checkExt6 20 mask = true := by decide
private theorem checkExt6_21 : ∀ mask : Fin 32, checkExt6 21 mask = true := by decide
private theorem checkExt6_22 : ∀ mask : Fin 32, checkExt6 22 mask = true := by decide
private theorem checkExt6_23 : ∀ mask : Fin 32, checkExt6 23 mask = true := by decide
private theorem checkExt6_24 : ∀ mask : Fin 32, checkExt6 24 mask = true := by decide
private theorem checkExt6_25 : ∀ mask : Fin 32, checkExt6 25 mask = true := by decide
private theorem checkExt6_26 : ∀ mask : Fin 32, checkExt6 26 mask = true := by decide
private theorem checkExt6_27 : ∀ mask : Fin 32, checkExt6 27 mask = true := by decide
private theorem checkExt6_28 : ∀ mask : Fin 32, checkExt6 28 mask = true := by decide
private theorem checkExt6_29 : ∀ mask : Fin 32, checkExt6 29 mask = true := by decide
private theorem checkExt6_30 : ∀ mask : Fin 32, checkExt6 30 mask = true := by decide
private theorem checkExt6_31 : ∀ mask : Fin 32, checkExt6 31 mask = true := by decide
private theorem checkExt6_32 : ∀ mask : Fin 32, checkExt6 32 mask = true := by decide
private theorem checkExt6_33 : ∀ mask : Fin 32, checkExt6 33 mask = true := by decide

/-- All `34 × 32` extensions pass `checkExt6`, verified per row over `Fin 32`. -/
theorem checkExt6_all (i : Fin 34) (mask : Fin 32) : checkExt6 i mask = true := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact checkExt6_0 mask
  | 1 => exact checkExt6_1 mask
  | 2 => exact checkExt6_2 mask
  | 3 => exact checkExt6_3 mask
  | 4 => exact checkExt6_4 mask
  | 5 => exact checkExt6_5 mask
  | 6 => exact checkExt6_6 mask
  | 7 => exact checkExt6_7 mask
  | 8 => exact checkExt6_8 mask
  | 9 => exact checkExt6_9 mask
  | 10 => exact checkExt6_10 mask
  | 11 => exact checkExt6_11 mask
  | 12 => exact checkExt6_12 mask
  | 13 => exact checkExt6_13 mask
  | 14 => exact checkExt6_14 mask
  | 15 => exact checkExt6_15 mask
  | 16 => exact checkExt6_16 mask
  | 17 => exact checkExt6_17 mask
  | 18 => exact checkExt6_18 mask
  | 19 => exact checkExt6_19 mask
  | 20 => exact checkExt6_20 mask
  | 21 => exact checkExt6_21 mask
  | 22 => exact checkExt6_22 mask
  | 23 => exact checkExt6_23 mask
  | 24 => exact checkExt6_24 mask
  | 25 => exact checkExt6_25 mask
  | 26 => exact checkExt6_26 mask
  | 27 => exact checkExt6_27 mask
  | 28 => exact checkExt6_28 mask
  | 29 => exact checkExt6_29 mask
  | 30 => exact checkExt6_30 mask
  | 31 => exact checkExt6_31 mask
  | 32 => exact checkExt6_32 mask
  | 33 => exact checkExt6_33 mask
  | _ + 34 => omega

/-- Every connected simple graph on `Fin 6` is isomorphic to one of the `112` graphs
enumerated in Section 4 (`paperGraph k` for some `k : Fin 112`). -/
theorem connected_fin6_iso_paperGraph (G : SimpleGraph (Fin 6)) (hG : G.Connected) :
    ∃ k : Fin 112, Nonempty (G ≃g paperGraph k) := by
  obtain ⟨i, ⟨e5⟩⟩ := fin5_iso_canon5 (G.comap Fin.castSucc)
  obtain ⟨mask, ⟨e6⟩⟩ := extendFin5_iso_of_restricted e5
  have hConnExt : (extendFin5 (canon5 i) mask).Connected := e6.connected_iff.mp hG
  obtain ⟨k, ⟨ek⟩⟩ := checkExt6_sound i mask (checkExt6_all i mask) hConnExt
  exact ⟨k, ⟨ek.comp e6⟩⟩

end Papers.arxiv_2309_05297
