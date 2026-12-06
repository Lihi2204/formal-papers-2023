module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Certified Quadrature Node Table (`arXiv:2307.13478v1`, Section 2.1, Table 1)

Internal integer-scaled rational enclosure table for the first-quadrant separatrix profile
`zeroSumIslandProfileSq` and arc-length integrand on `[0, zeroSumIslandApex]`, verified purely
in `ℤ` via `decide` and consumed privately by `Papers.arxiv_2307_13478.ZeroCirculationIslands`.
-/

public section

namespace Papers.arxiv_2307_13478

/-- Dyadic denominator `2048` for node coordinates `y = yn / qY`. -/
@[expose] def qY : Int := 2048
/-- Fixed decimal scale `10^7` for profile values, slopes, and secant lengths. -/
@[expose] def qS : Int := 10000000
/-- Fixed decimal scale `10^8` for exponential bounds `elo` and `ehi`. -/
@[expose] def qSE : Int := 100000000
/-- Fixed decimal scale `10^12` for dyadic step exponential bounds `qEStepLo`/`qEStepHi`. -/
@[expose] def qSstep : Int := 1000000000000
/-- Decimal denominator `10^5` for apex enclosure bounds `qYtLo`/`qYtHi`. -/
@[expose] def qYdec : Int := 100000
/-- Scaled lower bound `104362` (`1.04362`) for `zeroSumIslandApex`. -/
@[expose] def qYtLo : Int := 104362
/-- Scaled upper bound `104363` (`1.04363`) for `zeroSumIslandApex`. -/
@[expose] def qYtHi : Int := 104363
/-- Scaled lower bound for `Real.sqrt 3` at scale `qS`. -/
@[expose] def qSqrt3Lo : Int := 17320508
/-- Scaled upper bound for `Real.sqrt 3` at scale `qS`. -/
@[expose] def qSqrt3Hi : Int := 17320509
/-- Scaled tail chord lower bound for the arc-length integral on `[y_48, zeroSumIslandApex]`. -/
@[expose] def qCTail : Int := 158485

theorem qY_eq : qY = 2048 := rfl
theorem qS_eq : qS = 10000000 := rfl
theorem qSE_eq : qSE = 100000000 := rfl
theorem qSstep_eq : qSstep = 1000000000000 := rfl
theorem qYdec_eq : qYdec = 100000 := rfl
theorem qYtLo_eq : qYtLo = 104362 := rfl
theorem qYtHi_eq : qYtHi = 104363 := rfl
theorem qSqrt3Lo_eq : qSqrt3Lo = 17320508 := rfl
theorem qSqrt3Hi_eq : qSqrt3Hi = 17320509 := rfl
theorem qCTail_eq : qCTail = 158485 := rfl

/-- Certified lower bounds for `Real.exp (2 ^ k / 1024)` at scale `qSstep`. -/
@[expose] def qEStepLo : List Int :=
  [1000977039492,
    1001955033590,
    1003913889336,
    1007843097201,
    1015747708575,
    1031743407475,
    1064494458868]

/-- Certified upper bounds for `Real.exp (2 ^ k / 1024)` at scale `qSstep`. -/
@[expose] def qEStepHi : List Int :=
  [1000977039493,
    1001955033593,
    1003913889343,
    1007843097216,
    1015747708606,
    1031743407539,
    1064494459001]

theorem qEStepLo_zero : qEStepLo[0] = 1000977039492 := rfl
theorem qEStepHi_zero : qEStepHi[0] = 1000977039493 := rfl

/-- Certified node enclosure at `y = yn / qY`: `elo, ehi` bound `exp (2 * y)` (scale `qSE`),
`flo, fhi` bound `sqrt (profileSq y)` (scale `qS`), `slo, shi` bound `-f'(y)` (scale `qS`),
and `rlo, rhi` bound `sqrt (1 + slo^2)` and `sqrt (1 + shi^2)` (scale `qS`). -/
structure IslandNode where
  /-- Dyadic numerator so `y = yn / qY`. -/
  yn : Int
  /-- Dyadic step exponent `k` from the previous node. -/
  k : Fin 7
  /-- Scaled lower bound on `Real.exp (2 * y)` at scale `qSE`. -/
  elo : Int
  /-- Scaled upper bound on `Real.exp (2 * y)` at scale `qSE`. -/
  ehi : Int
  /-- Scaled lower bound on `Real.sqrt (zeroSumIslandProfileSq y)` at scale `qS`. -/
  flo : Int
  /-- Scaled upper bound on `Real.sqrt (zeroSumIslandProfileSq y)` at scale `qS`. -/
  fhi : Int
  /-- Scaled lower bound on `-f'(y)` at scale `qS`. -/
  slo : Int
  /-- Scaled upper bound on `-f'(y)` at scale `qS`. -/
  shi : Int
  /-- Scaled upper bound on `Real.sqrt (1 + (slo / qS)^2)` at scale `qS`. -/
  rlo : Int
  /-- Scaled upper bound on `Real.sqrt (1 + (shi / qS)^2)` at scale `qS`. -/
  rhi : Int
  deriving DecidableEq

/-- 49 dyadic quadrature nodes covering `[1/32, 2137/2048]`. -/
def qNodes : List IslandNode := [
  ⟨64, 6, 106449445, 106449446, 8656494, 8656496, 240679, 240708, 10002896, 10002897⟩,
  ⟨128, 6, 113314844, 113314846, 8645203, 8645205, 482083, 482097, 10011614, 10011615⟩,
  ⟨192, 6, 120623023, 120623026, 8626348, 8626350, 724945, 724954, 10026243, 10026244⟩,
  ⟨256, 6, 128402539, 128402543, 8599871, 8599873, 970011, 970018, 10046936, 10046937⟩,
  ⟨320, 6, 136683791, 136683796, 8565691, 8565693, 1218062, 1218067, 10073911, 10073912⟩,
  ⟨384, 6, 145499138, 145499144, 8523702, 8523704, 1469917, 1469921, 10107456, 10107457⟩,
  ⟨448, 6, 154883026, 154883033, 8473772, 8473774, 1726447, 1726452, 10147937, 10147938⟩,
  ⟨512, 6, 164872122, 164872131, 8415741, 8415742, 1988593, 1988596, 10195809, 10195809⟩,
  ⟨576, 6, 175505460, 175505470, 8349416, 8349418, 2257374, 2257378, 10251622, 10251623⟩,
  ⟨640, 6, 186824589, 186824601, 8274574, 8274575, 2533917, 2533921, 10316043, 10316044⟩,
  ⟨704, 6, 198873739, 198873753, 8190952, 8190954, 2819474, 2819478, 10389872, 10389873⟩,
  ⟨768, 6, 211699993, 211700009, 8098248, 8098250, 3115456, 3115460, 10474067, 10474068⟩,
  ⟨832, 6, 225353469, 225353487, 7996111, 7996113, 3423468, 3423471, 10569775, 10569776⟩,
  ⟨896, 6, 239887519, 239887539, 7884137, 7884138, 3745357, 3745360, 10678376, 10678377⟩,
  ⟨960, 6, 255358934, 255358957, 7761859, 7761861, 4083273, 4083276, 10801534, 10801535⟩,
  ⟨1024, 6, 271828170, 271828195, 7628739, 7628741, 4439747, 4439750, 10941269, 10941270⟩,
  ⟨1088, 6, 289359580, 289359608, 7484150, 7484152, 4817798, 4817802, 11100054, 11100055⟩,
  ⟨1152, 6, 308021669, 308021700, 7327364, 7327366, 5221072, 5221075, 11280940, 11280941⟩,
  ⟨1216, 6, 327887359, 327887393, 7157524, 7157526, 5654034, 5654037, 11487737, 11487739⟩,
  ⟨1280, 6, 349034276, 349034314, 6973620, 6973622, 6122239, 6122243, 11725264, 11725266⟩,
  ⟨1344, 6, 371545052, 371545094, 6774445, 6774446, 6632723, 6632726, 11999709, 11999711⟩,
  ⟨1408, 6, 395507649, 395507694, 6558541, 6558543, 7194561, 7194565, 12319161, 12319163⟩,
  ⟨1472, 6, 421015700, 421015749, 6324126, 6324128, 7819734, 7819739, 12694418, 12694421⟩,
  ⟨1536, 6, 448168879, 448168932, 6068981, 6068982, 8524473, 8524476, 13140268, 13140270⟩,
  ⟨1568, 5, 462395286, 462395342, 5932783, 5932784, 8913425, 8913429, 13395863, 13395866⟩,
  ⟨1600, 5, 477073287, 477073346, 5790285, 5790286, 9331452, 9331456, 13677573, 13677576⟩,
  ⟨1632, 5, 492217218, 492217280, 5641000, 5641002, 9783006, 9783012, 13989540, 13989544⟩,
  ⟨1664, 5, 507841869, 507841934, 5484363, 5484365, 10273569, 10273574, 14336884, 14336887⟩,
  ⟨1696, 5, 523962500, 523962568, 5319713, 5319714, 10809968, 10809972, 14726012, 14726015⟩,
  ⟨1728, 5, 540594855, 540594926, 5146268, 5146270, 11400840, 11400847, 15165064, 15165069⟩,
  ⟨1760, 5, 557755177, 557755252, 4963095, 4963097, 12057313, 12057320, 15664572, 15664577⟩,
  ⟨1792, 5, 575460226, 575460305, 4769060, 4769062, 12794006, 12794013, 16238430, 16238435⟩,
  ⟨1824, 5, 593727294, 593727376, 4562763, 4562765, 13630594, 13630602, 16905417, 16905423⟩,
  ⟨1856, 5, 612574221, 612574307, 4342444, 4342445, 14594315, 14594321, 17691638, 17691643⟩,
  ⟨1888, 5, 632019414, 632019503, 4105829, 4105830, 15724194, 15724200, 18634653, 18634658⟩,
  ⟨1920, 5, 652081863, 652081956, 3849899, 3849900, 17078568, 17078575, 19790844, 19790850⟩,
  ⟨1952, 5, 672781163, 672781260, 3570485, 3570487, 18749478, 18749491, 21249540, 21249551⟩,
  ⟨1984, 5, 694137529, 694137630, 3261538, 3261540, 20892844, 20892859, 23162706, 23162720⟩,
  ⟨2016, 5, 716171819, 716171924, 2913656, 2913658, 23799988, 23800007, 25815489, 25815506⟩,
  ⟨2048, 5, 738905552, 738905662, 2510682, 2510684, 28100436, 28100461, 29826742, 29826765⟩,
  ⟨2064, 4, 750541621, 750541734, 2279569, 2279572, 31214634, 31214678, 32777331, 32777373⟩,
  ⟨2080, 4, 762360931, 762361047, 2019875, 2019877, 35527770, 35527808, 36908298, 36908335⟩,
  ⟨2096, 4, 774366368, 774366487, 1718685, 1718687, 42106840, 42106892, 43278008, 43278059⟩,
  ⟨2112, 4, 786560863, 786560985, 1348471, 1348474, 54117664, 54117789, 55033822, 55033945⟩,
  ⟨2120, 3, 792729936, 792730060, 1116718, 1116721, 65621174, 65621355, 66378751, 66378930⟩,
  ⟨2128, 3, 798947393, 798947519, 820588, 820592, 89673164, 89673607, 90229022, 90229462⟩,
  ⟨2132, 2, 802074384, 802074512, 620988, 620993, 118741189, 118742153, 119161529, 119162490⟩,
  ⟨2136, 2, 805213614, 805213743, 311916, 311926, 236882715, 236890324, 237093696, 237101299⟩,
  ⟨2137, 0, 806000339, 806000469, 158477, 158495, 466437398, 466490405, 466544582, 466597577⟩
]

/-- 48 segment bounds `(clo, uhi)` for the arc-length integral on `[qNodes[i], qNodes[i+1]]`. -/
def qSegs : List (Int × Int) := [
  (312703, 312727), (313068, 313092), (313619, 313644),
  (314363, 314388), (315308, 315333), (316463, 316489),
  (317842, 317869), (319460, 319488), (321336, 321366),
  (323494, 323524), (325959, 325992), (328767, 328801),
  (331955, 331990), (335570, 335608), (339671, 339712),
  (344327, 344372), (349624, 349672), (355670, 355722),
  (362596, 362654), (370575, 370639), (379828, 379900),
  (390647, 390729), (403428, 403521), (207276, 207291),
  (211469, 211485), (216100, 216118), (221243, 221263),
  (226987, 227009), (233444, 233468), (240760, 240787),
  (249124, 249154), (258788, 258823), (270100, 270138),
  (283549, 283593), (299856, 299909), (320132, 320199),
  (346209, 346296), (381358, 381476), (432204, 432377),
  (243957, 243994), (271188, 271237), (311155, 311226),
  (378364, 378490), (235019, 235055), (298691, 298759),
  (200548, 200576), (309678, 309762), (153498, 153535)
]

theorem checkQNodes_len : qNodes.length = 49 := by decide

theorem checkQSegs_len : qSegs.length = 48 := by decide

/-- Indexed access into the 49-node quadrature table without exposing the full list. -/
@[expose] def qNode (i : Fin 49) : IslandNode :=
  qNodes[i.val]'(by rw [checkQNodes_len]; exact i.isLt)

/-- Indexed access into the 48-segment quadrature table without exposing the full list. -/
@[expose] def qSeg (i : Fin 48) : Int × Int :=
  qSegs[i.val]'(by rw [checkQSegs_len]; exact i.isLt)

theorem qNodes_getElem_eq (i : Fin 49) (h : i.val < qNodes.length) :
    qNodes[i.val]'h = qNode i := rfl

theorem qSegs_getElem_eq (i : Fin 48) (h : i.val < qSegs.length) :
    qSegs[i.val]'h = qSeg i := rfl

/-- Kernel-decidable integer certificate for single-node coordinate, profile, slope, and
arc-length integrand bounds. -/
@[expose] def checkQNode (n : IslandNode) : Bool :=
  decide (0 < n.yn) && decide (n.yn * qYdec < qYtLo * qY) &&
  decide (qSE < n.elo) && decide (n.elo ≤ n.ehi) &&
  decide (0 < n.flo) && decide (n.flo ≤ n.fhi) &&
  decide ((4 * qY ^ 2 * n.flo ^ 2 + (4 * n.yn ^ 2 + qY ^ 2) * qS ^ 2) * (n.ehi - qSE) ≤
    4 * n.yn * qY * qS ^ 2 * (n.ehi + qSE)) &&
  decide (4 * n.yn * qY * qS ^ 2 * (n.elo + qSE) ≤
    (4 * qY ^ 2 * n.fhi ^ 2 + (4 * n.yn ^ 2 + qY ^ 2) * qS ^ 2) * (n.elo - qSE)) &&
  decide (0 < n.slo) && decide (n.slo ≤ n.shi) &&
  decide (qY * (n.ehi - qSE) ≤ 2 * n.yn * (n.ehi + qSE)) &&
  decide (2 * n.slo * n.fhi * qY * (n.ehi - qSE) ^ 2 ≤
    qS ^ 2 * (2 * n.yn * (n.ehi ^ 2 + qSE ^ 2) - qY * (n.ehi ^ 2 - qSE ^ 2))) &&
  decide (qS ^ 2 * (2 * n.yn * (n.elo ^ 2 + qSE ^ 2) - qY * (n.elo ^ 2 - qSE ^ 2)) ≤
    2 * qY * n.shi * n.flo * (n.elo - qSE) ^ 2) &&
  decide (qS ^ 2 + n.slo ^ 2 ≤ n.rlo ^ 2) && decide (0 ≤ n.rlo) &&
  decide (qS ^ 2 + n.shi ^ 2 ≤ n.rhi ^ 2) && decide (0 ≤ n.rhi)

/-- Kernel-decidable integer certificate for adjacent node transitions and segment arc bounds. -/
@[expose] def checkQStep (a b : IslandNode) (seg : Int × Int) : Bool :=
  let hn := b.yn - a.yn
  decide (hn = (2 : Int) ^ b.k.val) &&
  decide (b.elo * qSstep ≤ a.elo * qEStepLo[b.k.val]) &&
  decide (a.ehi * qEStepHi[b.k.val] ≤ b.ehi * qSstep) &&
  decide (b.fhi < a.flo) &&
  decide (0 ≤ seg.1) &&
  decide ((seg.1 * qY) ^ 2 ≤ ((a.flo - b.fhi) * qY) ^ 2 + (hn * qS) ^ 2) &&
  decide (a.slo < b.shi) && decide (a.rlo ≤ b.rhi) &&
  decide (((b.shi * hn - (a.fhi - b.flo) * qY) * a.rlo +
    ((a.fhi - b.flo) * qY - a.slo * hn) * b.rhi) ≤ seg.2 * (b.shi - a.slo) * qY)

/-- Sum a function `f` over consecutive pairs in a list of nodes. -/
@[expose] def sumAdj (f : IslandNode → IslandNode → Int) : List IslandNode → Int
  | a :: b :: rest => f a b + sumAdj f (b :: rest)
  | _ => 0

/-- Sum a function `f` over a list of integer pairs. -/
@[expose] def sumList (f : Int × Int → Int) : List (Int × Int) → Int
  | x :: xs => f x + sumList f xs
  | [] => 0

/-- Scaled integer lower bound sum for `zeroSumIslandAreaCoeff`. -/
@[expose] def qAreaLoSum : Int :=
  2 * (qNode 0).yn * (qNode 0).flo +
    sumAdj (fun a b ↦ (a.flo + b.flo) * (b.yn - a.yn)) qNodes

/-- Scaled integer upper bound sum for `zeroSumIslandAreaCoeff`. -/
@[expose] def qAreaHiSum : Int :=
  4 * (qNode 0).yn * qY * qYdec * qSqrt3Hi +
    sumAdj (fun a b ↦
      let hn := b.yn - a.yn
      4 * qY * qYdec * (a.fhi + b.fhi) * hn + qYdec * (b.shi - a.slo) * hn ^ 2) qNodes +
    8 * qY * (qNode 48).fhi * (qYtHi * qY - (qNode 48).yn * qYdec)

/-- Scaled integer lower bound sum for `zeroSumIslandArcLength`. -/
@[expose] def qArcLoSum : Int :=
  (qNode 0).yn * qS + qY * (sumList Prod.fst qSegs + qCTail)

/-- Scaled integer upper bound sum for `zeroSumIslandArcLength`. -/
@[expose] def qArcHiSum : Int :=
  (qNode 0).yn * qYdec * (qNode 0).rhi +
    qY * qYdec * sumList Prod.snd qSegs +
    ((qNode 48).rlo - (qNode 48).slo) * (qYtHi * qY - (qNode 48).yn * qYdec) +
    qY * qYdec * (qNode 48).fhi

/-- Kernel-decidable global inequality check certifying the 3-decimal-place Table 1 bounds. -/
@[expose] def checkQSums : Bool :=
  decide ((qNode 0).yn = 64) &&
  decide ((qNode 0).k = 6) &&
  decide ((qNode 0).elo * (qSstep / qSE) ≤ qEStepLo[6]) &&
  decide (qEStepHi[6] ≤ (qNode 0).ehi * (qSstep / qSE)) &&
  decide ((qCTail * qY * qYdec) ^ 2 ≤
    ((qNode 48).flo * qY * qYdec) ^ 2 + ((qYtLo * qY - (qNode 48).yn * qYdec) * qS) ^ 2) &&
  decide (0 ≤ qCTail) &&
  decide (14245 * qY * qS < 10000 * qAreaLoSum) &&
  decide (10000 * qAreaHiSum < 14255 * 4 * qY ^ 2 * qYdec * qS) &&
  decide (15055 * qY * qS < 10000 * qArcLoSum) &&
  decide (10000 * qArcHiSum < 15065 * qY * qYdec * qS) &&
  decide (47435 * qY * qS < 10000 * (2 * qArcLoSum + qY * qSqrt3Lo)) &&
  decide (10000 * (2 * qArcHiSum + qY * qYdec * qSqrt3Hi) < 47445 * qY * qYdec * qS)

theorem checkQNodes_all : ∀ i : Fin 49, checkQNode (qNode i) = true := by decide

theorem checkQSteps_all :
    ∀ i : Fin 48, checkQStep (qNode i.castSucc) (qNode i.succ) (qSeg i) = true := by
  decide

theorem checkQSums_ok : checkQSums = true := by decide

theorem sumAdj_nil (f : IslandNode → IslandNode → Int) : sumAdj f [] = 0 := rfl

theorem sumAdj_singleton (f : IslandNode → IslandNode → Int) (a : IslandNode) :
    sumAdj f [a] = 0 := rfl

theorem sumAdj_cons₂ (f : IslandNode → IslandNode → Int) (a b : IslandNode)
    (rest : List IslandNode) :
    sumAdj f (a :: b :: rest) = f a b + sumAdj f (b :: rest) := rfl

theorem sumList_nil (f : Int × Int → Int) : sumList f [] = 0 := rfl

theorem sumList_cons (f : Int × Int → Int) (x : Int × Int) (xs : List (Int × Int)) :
    sumList f (x :: xs) = f x + sumList f xs := rfl

theorem qAreaLoSum_eq :
    qAreaLoSum = 2 * (qNode 0).yn * (qNode 0).flo +
      sumAdj (fun a b ↦ (a.flo + b.flo) * (b.yn - a.yn)) qNodes := rfl

theorem qAreaHiSum_eq :
    qAreaHiSum = 4 * (qNode 0).yn * qY * qYdec * qSqrt3Hi +
      sumAdj (fun a b ↦
        let hn := b.yn - a.yn
        4 * qY * qYdec * (a.fhi + b.fhi) * hn + qYdec * (b.shi - a.slo) * hn ^ 2) qNodes +
      8 * qY * (qNode 48).fhi * (qYtHi * qY - (qNode 48).yn * qYdec) := rfl

theorem qArcLoSum_eq :
    qArcLoSum = (qNode 0).yn * qS + qY * (sumList Prod.fst qSegs + qCTail) := rfl

theorem qArcHiSum_eq :
    qArcHiSum = (qNode 0).yn * qYdec * (qNode 0).rhi +
      qY * qYdec * sumList Prod.snd qSegs +
      ((qNode 48).rlo - (qNode 48).slo) * (qYtHi * qY - (qNode 48).yn * qYdec) +
      qY * qYdec * (qNode 48).fhi := rfl

theorem checkQNode_def (n : IslandNode) :
    checkQNode n = (decide (0 < n.yn) && decide (n.yn * qYdec < qYtLo * qY) &&
      decide (qSE < n.elo) && decide (n.elo ≤ n.ehi) &&
      decide (0 < n.flo) && decide (n.flo ≤ n.fhi) &&
      decide ((4 * qY ^ 2 * n.flo ^ 2 + (4 * n.yn ^ 2 + qY ^ 2) * qS ^ 2) * (n.ehi - qSE) ≤
        4 * n.yn * qY * qS ^ 2 * (n.ehi + qSE)) &&
      decide (4 * n.yn * qY * qS ^ 2 * (n.elo + qSE) ≤
        (4 * qY ^ 2 * n.fhi ^ 2 + (4 * n.yn ^ 2 + qY ^ 2) * qS ^ 2) * (n.elo - qSE)) &&
      decide (0 < n.slo) && decide (n.slo ≤ n.shi) &&
      decide (qY * (n.ehi - qSE) ≤ 2 * n.yn * (n.ehi + qSE)) &&
      decide (2 * n.slo * n.fhi * qY * (n.ehi - qSE) ^ 2 ≤
        qS ^ 2 * (2 * n.yn * (n.ehi ^ 2 + qSE ^ 2) - qY * (n.ehi ^ 2 - qSE ^ 2))) &&
      decide (qS ^ 2 * (2 * n.yn * (n.elo ^ 2 + qSE ^ 2) - qY * (n.elo ^ 2 - qSE ^ 2)) ≤
        2 * qY * n.shi * n.flo * (n.elo - qSE) ^ 2) &&
      decide (qS ^ 2 + n.slo ^ 2 ≤ n.rlo ^ 2) && decide (0 ≤ n.rlo) &&
      decide (qS ^ 2 + n.shi ^ 2 ≤ n.rhi ^ 2) && decide (0 ≤ n.rhi)) := rfl

theorem checkQStep_def (a b : IslandNode) (seg : Int × Int) :
    checkQStep a b seg = (let hn := b.yn - a.yn
      decide (hn = (2 : Int) ^ b.k.val) &&
      decide (b.elo * qSstep ≤ a.elo * qEStepLo[b.k.val]) &&
      decide (a.ehi * qEStepHi[b.k.val] ≤ b.ehi * qSstep) &&
      decide (b.fhi < a.flo) &&
      decide (0 ≤ seg.1) &&
      decide ((seg.1 * qY) ^ 2 ≤ ((a.flo - b.fhi) * qY) ^ 2 + (hn * qS) ^ 2) &&
      decide (a.slo < b.shi) && decide (a.rlo ≤ b.rhi) &&
      decide (((b.shi * hn - (a.fhi - b.flo) * qY) * a.rlo +
        ((a.fhi - b.flo) * qY - a.slo * hn) * b.rhi) ≤ seg.2 * (b.shi - a.slo) * qY)) := rfl

theorem checkQSums_def :
    checkQSums = (decide ((qNode 0).yn = 64) &&
      decide ((qNode 0).k = 6) &&
      decide ((qNode 0).elo * (qSstep / qSE) ≤ qEStepLo[6]) &&
      decide (qEStepHi[6] ≤ (qNode 0).ehi * (qSstep / qSE)) &&
      decide ((qCTail * qY * qYdec) ^ 2 ≤
        ((qNode 48).flo * qY * qYdec) ^ 2 + ((qYtLo * qY - (qNode 48).yn * qYdec) * qS) ^ 2) &&
      decide (0 ≤ qCTail) &&
      decide (14245 * qY * qS < 10000 * qAreaLoSum) &&
      decide (10000 * qAreaHiSum < 14255 * 4 * qY ^ 2 * qYdec * qS) &&
      decide (15055 * qY * qS < 10000 * qArcLoSum) &&
      decide (10000 * qArcHiSum < 15065 * qY * qYdec * qS) &&
      decide (47435 * qY * qS < 10000 * (2 * qArcLoSum + qY * qSqrt3Lo)) &&
      decide (10000 * (2 * qArcHiSum + qY * qYdec * qSqrt3Hi) < 47445 * qY * qYdec * qS)) := rfl

end Papers.arxiv_2307_13478
