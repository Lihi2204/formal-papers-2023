module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliot Glazer, "A Topological Tennenbaum
   Theorem", arXiv:2311.13699, https://arxiv.org/abs/2311.13699v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.LexGalvinPartition
public import Papers.arxiv_2311_13699.CantorMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Perfect

/-!
# Borel Order, Galvin Increasing Embeddings, Countable Cut, and Scale Level Sets

This module formalizes the descriptive set-theoretic and weak-arithmetic foundations of Elliot
Glazer's *A Topological Tennenbaum Theorem* (`arXiv:2311.13699v1`):

1. **Borelness of order, Euclidean remainder, and Gödel $\beta$-coding of $2^x$**:
   in any Polish Borel model of `FirstOrder.Arithmetic.paMinusTheory` with Borel addition, `≤` and
   `<` have analytic graph and analytic complement and are therefore Borel by Suslin's theorem
   (`measurableSet_le_of_measurable_add`, `measurableSet_lt_of_measurable_add`). In models of
   `FirstOrder.Arithmetic.qIOpenTheory` with Borel `+` and `*`, the Euclidean remainder
   `arithModOp` has Borel graph and is Borel measurable (`measurableSet_arithModOp_graph`,
   `measurable_arithModOp`), and in `FirstOrder.Arithmetic.qIDelta0ExpTheory` the unary
   exponential `FirstOrder.Arithmetic.pow2` is characterized by a Gödel $\beta$-sequence of
   `arithModOp` remainders (`pow2_eq_iff_arithModOp_witness`).
2. **Galvin's increasing Cantor embedding lemma**:
   every uncountable Borel subset `X ⊆ M` of a Polish Borel model of `paMinusTheory` with Borel
   addition admits a topological embedding `f : (ℕ → Bool) → M` with `Set.range f ⊆ X` that is
   strictly increasing from `Lex (ℕ → Bool)` (`increasing_embedding_of_uncountable_borel`).
3. **The countable-interval cut `countableCut` ($N$) and integer root floors**:
   in an uncountable Polish Borel model of `paMinusTheory` with Borel addition, the initial cut
   `countableCut M = ⋃_{|[0, x]| ≤ ℵ₀} [0, x]` has preimage contained in `{fun _ ↦ false}` under
   every lexicographically strictly increasing map from `ℕ → Bool` and is a proper subset of `M`
   (`preimage_countableCut_subset_zero`, `exists_notMem_countableCut`,
   `countableCut_ssubset_univ`). In `qIOpenTheory`, `countableCut M` contains standard numerals
   and is closed under `+`, `*`, and natural powers, so integer $k$-th root floors `rootFloor c k`
   of elements outside `countableCut M` stay outside `countableCut M`
   (`rootFloor_notMem_countableCut`).
4. **Scale sequences $A_n, B_n$, level sets $X_n$, and right-accumulation points**:
   for `c ∉ countableCut M`, the level sets `scaleLevelSet c n = {A_n * i : i < B_n}` are
   uncountable Borel sets below `c ^ 2` whose positive differences lie in `[A_n, A_n * B_n)` with
   `5 * (A_n * B_n) < A_{n + 1}` (`five_mul_scaleStepA_mul_scaleStepB_lt`,
   `measurableSet_scaleLevelSet`, `not_countable_scaleLevelSet`,
   `arithAbsDiff_bounds_of_mem_scaleLevelSet`), and every map from Cantor space into a
   second-countable metric space has a `toLex` right-accumulation point
   (`exists_not_right_isolated_eval`).

## Main declarations

- `Papers.arxiv_2311_13699.measurableSet_le_of_measurable_add`,
  `Papers.arxiv_2311_13699.measurableSet_lt_of_measurable_add`,
  `Papers.arxiv_2311_13699.arithModOp`,
  `Papers.arxiv_2311_13699.measurableSet_arithModOp_graph`,
  `Papers.arxiv_2311_13699.measurable_arithModOp`,
  `Papers.arxiv_2311_13699.pow2_eq_iff_arithModOp_witness`.
- `Papers.arxiv_2311_13699.increasing_embedding_of_uncountable_borel`.
- `Papers.arxiv_2311_13699.countableCut`,
  `Papers.arxiv_2311_13699.exists_notMem_countableCut`,
  `Papers.arxiv_2311_13699.rootFloor`,
  `Papers.arxiv_2311_13699.rootFloor_notMem_countableCut`.
- `Papers.arxiv_2311_13699.scaleStepA`, `Papers.arxiv_2311_13699.scaleStepB`,
  `Papers.arxiv_2311_13699.scaleLevelSet`,
  `Papers.arxiv_2311_13699.five_mul_scaleStepA_mul_scaleStepB_lt`,
  `Papers.arxiv_2311_13699.measurableSet_scaleLevelSet`,
  `Papers.arxiv_2311_13699.not_countable_scaleLevelSet`,
  `Papers.arxiv_2311_13699.arithAbsDiff_bounds_of_mem_scaleLevelSet`,
  `Papers.arxiv_2311_13699.exists_not_right_isolated_eval`.

## Source correspondence

- `main.tex` (`arXiv:2311.13699v1`), lines 130--168 and 251--262.

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13699

open Filter Function MeasureTheory Set Topology FirstOrder FirstOrder.Arithmetic

/-! ### 1. Borelness of Order, Euclidean Remainder, and `pow2` Witness Characterization -/

section BorelOrderAndMod

/-- In a Polish Borel model of `paMinusTheory` with Borel addition, the order relation
`{p : M × M | p.1 ≤ p.2}` is Borel measurable. -/
theorem measurableSet_le_of_measurable_add
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2) :
    MeasurableSet {p : M × M | p.1 ≤ p.2} := by
  obtain ⟨_, hcan, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  have : SuccAddOrder M := hsucc
  let S₁ : Set ((M × M) × M) := {q | q.1.1 + q.2 = q.1.2}
  have hS₁m : MeasurableSet S₁ :=
    measurableSet_eq_fun (hadd.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)
  have hle_eq : {p : M × M | p.1 ≤ p.2} = Prod.fst '' S₁ := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists]
    refine ⟨fun hxy ↦ ?_, fun ⟨a, b, z, hz, hab⟩ ↦ ?_⟩
    · obtain ⟨z, hz⟩ := exists_add_of_le hxy
      exact ⟨x, y, z, hz.symm, rfl⟩
    · cases hab
      change x + z = y at hz
      exact hz ▸ le_self_add
  let S₂ : Set ((M × M) × M) := {q | (q.1.2 + 1) + q.2 = q.1.1}
  have hS₂m : MeasurableSet S₂ := by
    have h1 : Measurable fun q : (M × M) × M ↦ q.1.2 + (1 : M) :=
      hadd.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
    exact measurableSet_eq_fun (hadd.comp (h1.prodMk measurable_snd))
      (measurable_fst.comp measurable_fst)
  have hcompl_eq : {p : M × M | p.1 ≤ p.2}ᶜ = Prod.fst '' S₂ := by
    ext ⟨x, y⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_image, Prod.exists]
    refine ⟨fun hyx ↦ ?_, fun ⟨a, b, z, hz, hab⟩ ↦ ?_⟩
    · obtain ⟨z, hz⟩ := exists_add_of_le (Order.add_one_le_iff.mpr hyx)
      exact ⟨x, y, z, hz.symm, rfl⟩
    · cases hab
      change (y + 1) + z = x at hz
      exact Order.add_one_le_iff.mp (hz ▸ le_self_add)
  have han₁ : AnalyticSet {p : M × M | p.1 ≤ p.2} := by
    rw [hle_eq]; exact hS₁m.analyticSet.image_of_continuous continuous_fst
  have han₂ : AnalyticSet {p : M × M | p.1 ≤ p.2}ᶜ := by
    rw [hcompl_eq]; exact hS₂m.analyticSet.image_of_continuous continuous_fst
  exact han₁.measurableSet_of_compl han₂

/-- In a Polish Borel model of `paMinusTheory` with Borel addition, the strict order relation
`{p : M × M | p.1 < p.2}` is Borel measurable. -/
theorem measurableSet_lt_of_measurable_add
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2) :
    MeasurableSet {p : M × M | p.1 < p.2} := by
  have heq : {p : M × M | p.1 < p.2} = (Prod.swap ⁻¹' {p : M × M | p.1 ≤ p.2})ᶜ := by
    ext ⟨x, y⟩; simp [not_le]
  rw [heq]
  exact (measurable_swap (measurableSet_le_of_measurable_add hadd)).compl

/-- Subtraction-free Euclidean remainder `x mod y` in any model of `qIOpenTheory`, returning `0`
when `y ≤ 0`. -/
noncomputable def arithModOp {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y : M) : M :=
  if hy : 0 < y then (existsUnique_divMod_of_models_qIOpenTheory x y hy).exists.choose.2
  else 0

theorem arithModOp_def {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y : M) :
    arithModOp x y =
      if hy : 0 < y then (existsUnique_divMod_of_models_qIOpenTheory x y hy).exists.choose.2
      else 0 := by rfl

@[simp, grind =]
theorem arithModOp_zero_right {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x : M) :
    arithModOp x 0 = 0 := by
  simp only [arithModOp, dite_eq_right (lt_irrefl (0 : M))]

/-- For `0 < y`, the Euclidean remainder satisfies `arithModOp x y < y`. -/
theorem arithModOp_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y : M) (hy : 0 < y) :
    arithModOp x y < y := by
  simp only [arithModOp, dite_eq_left hy]
  exact (existsUnique_divMod_of_models_qIOpenTheory x y hy).exists.choose_spec.1

/-- Euclidean division identity `arithFloorDiv x y * y + arithModOp x y = x` for `0 < y`. -/
theorem arithFloorDiv_mul_add_arithModOp {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y : M) (hy : 0 < y) :
    arithFloorDiv x y * y + arithModOp x y = x := by
  rw [arithFloorDiv_def, arithModOp_def]
  simp only [dite_eq_left hy]
  exact (existsUnique_divMod_of_models_qIOpenTheory x y hy).exists.choose_spec.2.symm

/-- Characterization of the Euclidean remainder `arithModOp x y = r` for `0 < y`. -/
theorem arithModOp_eq_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y r : M) (hy : 0 < y) :
    arithModOp x y = r ↔ r < y ∧ ∃ q : M, x = q * y + r := by
  constructor
  · rintro rfl
    exact ⟨arithModOp_lt x y hy, arithFloorDiv x y,
      (arithFloorDiv_mul_add_arithModOp x y hy).symm⟩
  · rintro ⟨hr, q, hqr⟩
    have huniq := (existsUnique_divMod_of_models_qIOpenTheory x y hy).unique
      (y₂ := (q, r)) (existsUnique_divMod_of_models_qIOpenTheory x y hy).exists.choose_spec
      ⟨hr, hqr⟩
    rw [arithModOp_def]
    simp only [dite_eq_left hy]
    exact congrArg Prod.snd huniq

private lemma arithModOp_eq_iff_exists {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y r : M) :
    arithModOp x y = r ↔
      ∃ q : M, (y = 0 ∧ r = 0) ∨ (0 < y ∧ r < y ∧ x = q * y + r) := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  by_cases hy0 : y = 0
  · subst hy0
    simp only [arithModOp_zero_right, true_and, lt_irrefl, false_and, or_false]
    exact ⟨fun hr ↦ ⟨0, hr.symm⟩, fun ⟨_, hr⟩ ↦ hr.symm⟩
  · have hy : 0 < y := lt_of_le_of_ne zero_le (Ne.symm hy0)
    rw [arithModOp_eq_iff x y r hy]
    simp only [hy0, false_and, hy, true_and, false_or]
    exact ⟨fun ⟨hr, q, hq⟩ ↦ ⟨q, hr, hq⟩, fun ⟨q, hr, hq⟩ ↦ ⟨hr, q, hq⟩⟩

/-- In a Polish Borel model of `qIOpenTheory` with Borel `+` and `*`, the graph of `arithModOp`
is Borel measurable in `(M × M) × M`. -/
theorem measurableSet_arithModOp_graph
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) :
    MeasurableSet {p : (M × M) × M | arithModOp p.1.1 p.1.2 = p.2} := by
  have hlt_m : MeasurableSet {p : M × M | p.1 < p.2} := measurableSet_lt_of_measurable_add hadd
  let W : Set (((M × M) × M) × M) :=
    {w | (w.1.1.2 = 0 ∧ w.1.2 = 0) ∨
      (0 < w.1.1.2 ∧ w.1.2 < w.1.1.2 ∧ w.1.1.1 = w.2 * w.1.1.2 + w.1.2)}
  have hWm : MeasurableSet W := by
    have hx : Measurable fun w : ((M × M) × M) × M ↦ w.1.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hy : Measurable fun w : ((M × M) × M) × M ↦ w.1.1.2 :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hr : Measurable fun w : ((M × M) × M) × M ↦ w.1.2 := measurable_snd.comp measurable_fst
    have hq : Measurable fun w : ((M × M) × M) × M ↦ w.2 := measurable_snd
    exact ((measurableSet_eq_fun hy measurable_const).inter
        (measurableSet_eq_fun hr measurable_const)).union
      (((measurable_const.prodMk hy) hlt_m).inter (((hr.prodMk hy) hlt_m).inter
        (measurableSet_eq_fun hx (hadd.comp ((hmul.comp (hq.prodMk hy)).prodMk hr)))))
  let G : Set ((M × M) × M) := {p | arithModOp p.1.1 p.1.2 = p.2}
  have hG_eq : G = Prod.fst '' W := by
    ext ⟨⟨x, y⟩, r⟩
    simp only [G, W, mem_ofPred_eq, mem_image, Prod.exists, arithModOp_eq_iff_exists]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨x, y, r, q, hq, rfl⟩,
      fun ⟨x', y', r', q, hq, heq⟩ ↦ by cases heq; exact ⟨q, hq⟩⟩
  let Wc : Set (((M × M) × M) × (M × M)) :=
    {u | u.2.1 ≠ u.1.2 ∧ ((u.1.1.2 = 0 ∧ u.2.1 = 0) ∨
      (0 < u.1.1.2 ∧ u.2.1 < u.1.1.2 ∧ u.1.1.1 = u.2.2 * u.1.1.2 + u.2.1))}
  have hWcm : MeasurableSet Wc := by
    have hmap : Measurable fun u : ((M × M) × M) × (M × M) ↦ (((u.1.1, u.2.1), u.2.2)) :=
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact ((measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_fst)).compl).inter (hmap hWm)
  have hGc_eq : Gᶜ = Prod.fst '' Wc := by
    ext ⟨⟨x, y⟩, r⟩
    simp only [G, Wc, mem_compl_iff, mem_ofPred_eq, mem_image, Prod.exists]
    refine ⟨fun hne ↦ ?_, fun ⟨x', y', r', r₀, q, ⟨hne, hq⟩, heq⟩ ↦ ?_⟩
    · obtain ⟨q, hq⟩ := (arithModOp_eq_iff_exists x y (arithModOp x y)).mp rfl
      exact ⟨x, y, r, arithModOp x y, q, ⟨hne, hq⟩, rfl⟩
    · cases heq
      exact ((arithModOp_eq_iff_exists x y r₀).mpr ⟨q, hq⟩) ▸ hne
  have hG_an : AnalyticSet G := hG_eq ▸ hWm.analyticSet.image_of_continuous continuous_fst
  have hGc_an : AnalyticSet Gᶜ := hGc_eq ▸ hWcm.analyticSet.image_of_continuous continuous_fst
  exact hG_an.measurableSet_of_compl hGc_an

/-- In a Polish Borel model of `qIOpenTheory` with Borel `+` and `*`, the Euclidean remainder
`fun p : M × M ↦ arithModOp p.1 p.2` is Borel measurable. -/
theorem measurable_arithModOp
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) :
    Measurable fun p : M × M ↦ arithModOp p.1 p.2 := by
  have hGm := measurableSet_arithModOp_graph hadd hmul
  have hpre_an : ∀ {s : Set M}, MeasurableSet s →
      AnalyticSet ((fun p : M × M ↦ arithModOp p.1 p.2) ⁻¹' s) := fun {s} hs ↦ by
    have heq : (fun p : M × M ↦ arithModOp p.1 p.2) ⁻¹' s =
        Prod.fst '' ({q : (M × M) × M | arithModOp q.1.1 q.1.2 = q.2} ∩ (Prod.snd ⁻¹' s)) := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists]
      exact ⟨fun h ↦ ⟨x, y, arithModOp x y, ⟨rfl, h⟩, rfl⟩,
        fun ⟨x', y', r, ⟨hr, hrs⟩, heq⟩ ↦ by cases heq; exact hr.symm ▸ hrs⟩
    rw [heq]
    exact (hGm.inter (measurable_snd hs)).analyticSet.image_of_continuous continuous_fst
  exact fun _ hs ↦ (hpre_an hs).measurableSet_of_compl (hpre_an hs.compl)

/-- Gödel $\beta$-remainder characterization of `pow2 x = y` in any model of `qIDelta0ExpTheory`
via `arithModOp`. -/
theorem pow2_eq_iff_arithModOp_witness
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ qIDelta0ExpTheory] (x y : M) :
    pow2 x = y ↔ ∃ z₁ z₂ : M,
      arithModOp z₁ (z₂ + 1) = 1 ∧
      arithModOp z₁ ((x + 1) * z₂ + 1) = y ∧
      ∀ i < x, 2 * arithModOp z₁ ((i + 1) * z₂ + 1) =
        arithModOp z₁ ((i + 2) * z₂ + 1) := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  have hbeta : ∀ z₁ z₂ j v : M,
      betaRemFormula.Realize Empty.elim ![z₁, z₂, j, v] ↔
        arithModOp z₁ ((j + 1) * z₂ + 1) = v := fun z₁ z₂ j v ↦ by
    have hpos : 0 < (j + 1) * z₂ + 1 := lt_of_lt_of_le zero_lt_one le_add_self
    rw [realize_betaRemFormula_iff_of_paMinus, add_comm 1 ((j + 1) * z₂),
      arithModOp_eq_iff z₁ ((j + 1) * z₂ + 1) v hpos]
  rw [eq_comm, ← expGraphFormula_iff_eq_pow2, realize_expGraphFormula_iff]
  refine exists_congr fun z₁ ↦ exists_congr fun z₂ ↦ ?_
  rw [realize_expWitnessFormula_iff]
  have h0_eq : ((0 : M) + 1) * z₂ + 1 = z₂ + 1 := by ring
  have h2_eq : ∀ i : M, ((i + 1) + 1) * z₂ + 1 = (i + 2) * z₂ + 1 := fun i ↦ by ring
  constructor
  · rintro ⟨hb0, hstep, hbx⟩
    refine ⟨?_, (hbeta z₁ z₂ x y).mp hbx, fun i hi ↦ ?_⟩
    · have h0 := (hbeta z₁ z₂ 0 1).mp hb0; rwa [h0_eq] at h0
    · obtain ⟨u, _, hui, hui1⟩ := hstep i hi
      have hu : arithModOp z₁ ((i + 1) * z₂ + 1) = u := (hbeta z₁ z₂ i u).mp hui
      have hu1 : arithModOp z₁ (((i + 1) + 1) * z₂ + 1) = u + u :=
        (hbeta z₁ z₂ (i + 1) (u + u)).mp hui1
      rw [h2_eq i, ← two_mul, ← hu] at hu1
      exact hu1.symm
  · rintro ⟨hm0, hmx, hmstep⟩
    refine ⟨?_, fun i hi ↦ ?_, (hbeta z₁ z₂ x y).mpr hmx⟩
    · rw [hbeta z₁ z₂ 0 1, h0_eq]; exact hm0
    · let u := arithModOp z₁ ((i + 1) * z₂ + 1)
      have hpos : 0 < (i + 1) * z₂ + 1 := lt_of_lt_of_le zero_lt_one le_add_self
      have hule : u ≤ z₁ := (arithFloorDiv_mul_add_arithModOp z₁ _ hpos) ▸ le_add_self
      refine ⟨u, hule, (hbeta z₁ z₂ i u).mpr rfl, ?_⟩
      rw [hbeta z₁ z₂ (i + 1) (u + u), h2_eq i, ← two_mul]
      exact (hmstep i hi).symm

end BorelOrderAndMod

/-! ### 2. Galvin Increasing Embedding Lemma -/

section GalvinEmbedding

/-- Every uncountable Borel subset `X ⊆ M` of a Polish Borel model of `paMinusTheory` with Borel
addition admits a topological embedding `f : (ℕ → Bool) → M` with `Set.range f ⊆ X` that is
strictly increasing from `Lex (ℕ → Bool)` to `M`. -/
theorem increasing_embedding_of_uncountable_borel
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    {X : Set M} (hXm : MeasurableSet X) (hXunc : ¬ X.Countable) :
    ∃ f : (ℕ → Bool) → M, Topology.IsEmbedding f ∧ Set.range f ⊆ X ∧
      ∀ s t : ℕ → Bool, toLex s < toLex t → f s < f t := by
  obtain ⟨g, hg_range, hg_cont, hg_inj⟩ :=
    MeasurableSet.exists_nat_bool_injection_of_not_countable hXm hXunc
  let A : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | (toLex p.1 < toLex p.2 ∧ g p.1 < g p.2) ∨ (toLex p.2 < toLex p.1 ∧ g p.2 < g p.1)}
  have hsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A := fun _ _ h ↦ h.symm
  have hAm : MeasurableSet A := by
    have hlt_M := measurableSet_lt_of_measurable_add hadd
    have h1 : MeasurableSet
        {p : (ℕ → Bool) × (ℕ → Bool) | toLex p.1 < toLex p.2 ∧ g p.1 < g p.2} :=
      Descriptive.measurableSet_toLex_lt.inter ((hg_cont.prodMap hg_cont).measurable hlt_M)
    exact h1.union (measurable_swap h1)
  obtain ⟨φ, hφ_cont, hφ_mono, hpart⟩ := Descriptive.galvin_partition_of_measurableSet hsym hAm
  have hφ_inj : Injective φ := fun x y hxy ↦
    ofLex.injective (hφ_mono.injective (congrArg toLex hxy))
  rcases hpart with hIn | hOut
  · let f : (ℕ → Bool) → M := g ∘ φ
    refine ⟨f, ((hg_cont.comp hφ_cont).isClosedEmbedding (hg_inj.comp hφ_inj)).isEmbedding,
      (range_comp_subset_range φ g).trans hg_range, fun s t hst ↦ ?_⟩
    have hne : s ≠ t := fun h ↦ hst.ne (congrArg toLex h)
    rcases hIn s t hne with ⟨_, hglt⟩ | ⟨hφ_gt, _⟩
    · exact hglt
    · exact (lt_asymm (hφ_mono hst) hφ_gt).elim
  · let f : (ℕ → Bool) → M := g ∘ φ ∘ Descriptive.cantorComplHomeomorph
    have hf_cont : Continuous f :=
      hg_cont.comp (hφ_cont.comp Descriptive.cantorComplHomeomorph.continuous)
    have hf_inj : Injective f :=
      hg_inj.comp (hφ_inj.comp Descriptive.cantorComplHomeomorph.injective)
    refine ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding,
      (range_comp_subset_range _ g).trans hg_range, fun s t hst ↦ ?_⟩
    let s' := Descriptive.cantorComplHomeomorph s
    let t' := Descriptive.cantorComplHomeomorph t
    have hts' : toLex t' < toLex s' :=
      (Descriptive.toLex_cantorComplHomeomorph_lt_iff t s).mpr hst
    have hne' : t' ≠ s' := fun h ↦ hts'.ne (congrArg toLex h)
    have hg_ne : g (φ t') ≠ g (φ s') := fun h ↦ hne' (hφ_inj (hg_inj h))
    rcases lt_or_gt_of_ne hg_ne with hlt | hgt
    · exact (hOut t' s' hne' (Or.inl ⟨hφ_mono hts', hlt⟩)).elim
    · exact hgt

end GalvinEmbedding

/-! ### 3. The Countable-Interval Cut $N$ and Integer Root Floors -/

section CountableCut

/-- Cantor diagonalization: Cantor space `ℕ → Bool` is uncountable. -/
theorem not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro hc
  classical
  obtain ⟨e, he⟩ := hc.exists_injective_nat'
  let g : ℕ → ℕ → Bool := fun n ↦ if h : ∃ s : ℕ → Bool, e s = n then h.choose else fun _ ↦ false
  let d : ℕ → Bool := fun n ↦ !(g n n)
  have hex : ∃ s : ℕ → Bool, e s = e d := ⟨d, rfl⟩
  have hgd : g (e d) = d := by simp only [g, dite_eq_left hex]; exact he hex.choose_spec
  have hdiag : g (e d) (e d) = !(g (e d) (e d)) := congrFun hgd (e d)
  cases hval : g (e d) (e d) <;> simp [hval] at hdiag

/-- The initial cut `N = ⋃_{|[0, x]| ≤ ℵ₀} [0, x]` of elements with countable closed interval
`[0, x]`. -/
def countableCut (M : Type*) [Zero M] [Preorder M] : Set M :=
  ⋃ (x : M) (_ : (Set.Icc (0 : M) x).Countable), Set.Icc (0 : M) x

theorem countableCut_def (M : Type*) [Zero M] [Preorder M] :
    countableCut M = ⋃ (x : M) (_ : (Set.Icc (0 : M) x).Countable), Set.Icc (0 : M) x := by
  rfl

@[simp, grind =]
theorem mem_countableCut_iff {M : Type*} [Zero M] [Preorder M] {y : M} :
    y ∈ countableCut M ↔ (0 : M) ≤ y ∧ (Set.Icc (0 : M) y).Countable := by
  rw [countableCut_def]
  simp only [mem_iUnion]
  refine ⟨fun ⟨x, hcnt, hy0, hyx⟩ ↦ ⟨hy0, hcnt.mono (Icc_subset_Icc_right hyx)⟩,
    fun ⟨hy0, hcnt⟩ ↦ ⟨y, hcnt, hy0, le_rfl⟩⟩

/-- In any model of `paMinusTheory`, `y ∈ countableCut M` iff `Set.Icc 0 y` is countable. -/
theorem mem_countableCut_iff_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {y : M} :
    y ∈ countableCut M ↔ (Set.Icc (0 : M) y).Countable := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  simp

/-- Downward closure of `countableCut M` on nonnegative elements `0 ≤ y ≤ x`. -/
theorem isLowerSet_countableCut {M : Type*} [Zero M] [Preorder M] {x y : M}
    (hy0 : (0 : M) ≤ y) (hyx : y ≤ x) (hx : x ∈ countableCut M) :
    y ∈ countableCut M := by
  rw [mem_countableCut_iff] at hx ⊢
  exact ⟨hy0, hx.2.mono (Icc_subset_Icc_right hyx)⟩

/-- Under any lexicographically strictly increasing map `f : (ℕ → Bool) → M` into a nonnegatively
ordered linear order, the preimage of `countableCut M` is contained in `{fun _ ↦ false}`. -/
theorem preimage_countableCut_subset_zero
    {M : Type*} [Zero M] [LinearOrder M] (h0 : ∀ x : M, 0 ≤ x)
    {f : (ℕ → Bool) → M} (hf : ∀ s t : ℕ → Bool, toLex s < toLex t → f s < f t) :
    f ⁻¹' countableCut M ⊆ {fun _ ↦ false} := by
  intro s hs
  rw [mem_preimage, mem_countableCut_iff] at hs
  rw [mem_singleton_iff]
  by_contra hs_ne
  have hex : ∃ i : ℕ, s i = true := by
    by_contra hall; push Not at hall; apply hs_ne; ext i
    cases hsi : s i
    · rfl
    · exact absurd hsi (hall i)
  obtain ⟨i, hsi⟩ := hex
  let Φ : (ℕ → Bool) → (ℕ → Bool) := fun t j ↦
    if j < i then s j else if j = i then false else t (j - (i + 1))
  have hΦ_inj : Injective Φ := fun t₁ t₂ h ↦ by
    ext k
    have hk := congrFun h (i + 1 + k)
    have h1 : ¬ i + 1 + k < i := by omega
    have h2 : i + 1 + k ≠ i := by omega
    have h3 : i + 1 + k - (i + 1) = k := by omega
    simpa [Φ, h1, h2, h3] using hk
  have hΦ_lt : ∀ t : ℕ → Bool, toLex (Φ t) < toLex s := fun t ↦
    ⟨i, fun j hj ↦ by change Φ t j = s j; simp [Φ, hj],
      by change Φ t i < s i; simp [Φ, hsi]⟩
  have hf_inj : Injective f := fun u₁ u₂ heq ↦ by
    by_contra hne
    have hlex : toLex u₁ ≠ toLex u₂ := fun h ↦ hne (ofLex.injective h)
    rcases lt_or_gt_of_ne hlex with h | h
    · exact (hf u₁ u₂ h).ne heq
    · exact (hf u₂ u₁ h).ne' heq
  let ψ : (ℕ → Bool) → Set.Icc (0 : M) (f s) := fun t ↦
    ⟨f (Φ t), h0 (f (Φ t)), (hf (Φ t) s (hΦ_lt t)).le⟩
  have hψ_inj : Injective ψ := fun t₁ t₂ h ↦ hΦ_inj (hf_inj (congrArg Subtype.val h))
  obtain ⟨e, he⟩ := hs.2.to_subtype.exists_injective_nat'
  exact not_countable_cantor ⟨⟨e ∘ ψ, he.comp hψ_inj⟩⟩

/-- In an uncountable Polish Borel model of `paMinusTheory` with Borel addition, there exists an
element `c ∉ countableCut M`. -/
theorem exists_notMem_countableCut
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]
    (hunc : ¬ Countable M) (hadd : Measurable fun p : M × M ↦ p.1 + p.2) :
    ∃ c : M, c ∉ countableCut M := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  have huniv_unc : ¬ (Set.univ : Set M).Countable := by rwa [Set.countable_univ_iff]
  obtain ⟨f, -, -, hf_mono⟩ :=
    increasing_embedding_of_uncountable_borel hadd MeasurableSet.univ huniv_unc
  refine ⟨f (fun _ ↦ true), fun hmem ↦ ?_⟩
  have h0 := congrFun (mem_singleton_iff.mp
    (preimage_countableCut_subset_zero (fun _ ↦ zero_le) hf_mono hmem)) 0
  simp at h0

/-- In an uncountable Polish Borel model of `paMinusTheory` with Borel addition, `countableCut M`
is a proper subset of `Set.univ`. -/
theorem countableCut_ssubset_univ
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]
    (hunc : ¬ Countable M) (hadd : Measurable fun p : M × M ↦ p.1 + p.2) :
    countableCut M ⊂ Set.univ := by
  rw [ssubset_univ_iff, ne_eq, eq_univ_iff_forall]
  push Not
  exact exists_notMem_countableCut hunc hadd

/-- Every standard numeral `(n : M)` belongs to `countableCut M` in any model of
`paMinusTheory`. -/
theorem natCast_mem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (n : ℕ) :
    (n : M) ∈ countableCut M := by
  obtain ⟨h1, hcan, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  have : SuccAddOrder M := hsucc
  rw [mem_countableCut_iff]
  exact ⟨zero_le, (Set.countable_range (Nat.cast : ℕ → M)).mono fun _ hx ↦
    mem_range_natCast_of_le_natCast hx.2⟩

/-- Every element `c ∉ countableCut M` strictly dominates every standard numeral `(n : M)`. -/
theorem natCast_lt_of_notMem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    (n : M) < c := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  by_contra hge
  exact hc (isLowerSet_countableCut zero_le (le_of_not_gt hge) (natCast_mem_countableCut n))

/-- `countableCut M` is closed under addition in any model of `paMinusTheory`. -/
theorem add_mem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {a b : M}
    (ha : a ∈ countableCut M) (hb : b ∈ countableCut M) :
    a + b ∈ countableCut M := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  rw [mem_countableCut_iff] at ha hb ⊢
  refine ⟨zero_le, (ha.2.union (hb.2.image (a + ·))).mono fun x hx ↦ ?_⟩
  rcases le_total x a with hxa | hax
  · exact Or.inl ⟨zero_le, hxa⟩
  · obtain ⟨y, rfl⟩ := exists_add_of_le hax
    exact Or.inr ⟨y, ⟨zero_le, le_of_add_le_add_left hx.2⟩, rfl⟩

/-- `countableCut M` is closed under multiplication in any model of `qIOpenTheory`. -/
theorem mul_mem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {a b : M}
    (ha : a ∈ countableCut M) (hb : b ∈ countableCut M) :
    a * b ∈ countableCut M := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hb_pos : 0 < b := lt_of_le_of_ne zero_le (Ne.symm hb0)
    rw [mem_countableCut_iff] at ha hb ⊢
    refine ⟨zero_le,
      ((ha.2.prod hb.2).image (fun p : M × M ↦ p.1 * b + p.2)).mono fun x hx ↦ ?_⟩
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · obtain ⟨q, r, hr_lt, hqr⟩ := exists_divMod_of_models_qIOpenTheory x b hb_pos
      have hqa : q ≤ a := by
        by_contra hq_gt
        have haq : a ≤ q := le_of_lt (lt_of_not_ge hq_gt)
        have hle : a * b ≤ x :=
          (mul_le_mul_of_nonneg_right haq hb_pos.le).trans (hqr ▸ le_self_add)
        exact not_lt_of_ge hle hlt
      exact ⟨(q, r), ⟨⟨zero_le, hqa⟩, ⟨zero_le, hr_lt.le⟩⟩, hqr.symm⟩
    · exact ⟨(a, 0), ⟨⟨zero_le, le_rfl⟩, ⟨zero_le, hb_pos.le⟩⟩, add_zero (a * b)⟩

/-- `countableCut M` is closed under standard natural powers in any model of `qIOpenTheory`. -/
theorem pow_mem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {a : M}
    (ha : a ∈ countableCut M) (k : ℕ) :
    a ^ k ∈ countableCut M := by
  induction k with
  | zero => simpa using natCast_mem_countableCut (M := M) 1
  | succ k ih => rw [_root_.pow_succ]; exact mul_mem_countableCut ih ha

/-- Integer `k`-th root floor `⌊c^{1/k}⌋` in any model of `qIOpenTheory` for `0 < k`. -/
noncomputable def rootFloor {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (k : ℕ) (hk : 0 < k) : M :=
  (existsUnique_root_floor_of_models_qIOpenTheory c hk).choose

theorem rootFloor_def {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (k : ℕ) (hk : 0 < k) :
    rootFloor c k hk = (existsUnique_root_floor_of_models_qIOpenTheory c hk).choose := by
  rfl

/-- Defining inequalities `rootFloor c k hk ^ k ≤ c ∧ c < (rootFloor c k hk + 1) ^ k`. -/
theorem rootFloor_spec {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (k : ℕ) (hk : 0 < k) :
    rootFloor c k hk ^ k ≤ c ∧ c < (rootFloor c k hk + 1) ^ k :=
  (existsUnique_root_floor_of_models_qIOpenTheory c hk).choose_spec.1

/-- If `c ∉ countableCut M`, then `rootFloor c k hk ∉ countableCut M` for every `0 < k`. -/
theorem rootFloor_notMem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M)
    (k : ℕ) (hk : 0 < k) :
    rootFloor c k hk ∉ countableCut M := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  intro hr
  have hr1 : rootFloor c k hk + 1 ∈ countableCut M := by
    simpa using add_mem_countableCut hr (natCast_mem_countableCut (M := M) 1)
  exact hc (isLowerSet_countableCut zero_le (rootFloor_spec c k hk).2.le
    (pow_mem_countableCut hr1 k))

end CountableCut

/-! ### 4. Scale Sequences $A_n, B_n$ and Uncountable Borel Level Sets $X_n$ -/

section ScaleLevelSets

/-- Scale step `A_n = ⌊(c^{2^{n+1} - 1})^{1/2^n}⌋` representing `c^{2 - 2^{-n}}`. -/
noncomputable def scaleStepA {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) : M :=
  rootFloor (c ^ (2 ^ (n + 1) - 1)) (2 ^ n) (pow_pos zero_lt_two n)

theorem scaleStepA_def {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) :
    scaleStepA c n = rootFloor (c ^ (2 ^ (n + 1) - 1)) (2 ^ n) (pow_pos zero_lt_two n) := by
  rfl

/-- Scale bound `B_n = ⌊c^{1/2^{n+2}}⌋` representing `c^{2^{-n-2}}`. -/
noncomputable def scaleStepB {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) : M :=
  rootFloor c (2 ^ (n + 2)) (pow_pos zero_lt_two (n + 2))

theorem scaleStepB_def {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) :
    scaleStepB c n = rootFloor c (2 ^ (n + 2)) (pow_pos zero_lt_two (n + 2)) := by
  rfl

/-- Uncountable Borel level set `X_n = {A_n * i : i < B_n}`. -/
noncomputable def scaleLevelSet {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) : Set M :=
  (fun i : M ↦ scaleStepA c n * i) '' {i : M | i < scaleStepB c n}

theorem scaleLevelSet_def {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) :
    scaleLevelSet c n = (fun i : M ↦ scaleStepA c n * i) '' {i : M | i < scaleStepB c n} := by
  rfl

@[simp, grind =]
theorem mem_scaleLevelSet_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} {n : ℕ} {x : M} :
    x ∈ scaleLevelSet c n ↔ ∃ i < scaleStepB c n, scaleStepA c n * i = x := by
  rw [scaleLevelSet_def]
  simp only [mem_image, mem_ofPred_eq]

private lemma pow_le_pow_left_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {a b : M} (hab : a ≤ b) :
    ∀ k : ℕ, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [_root_.pow_succ, _root_.pow_succ]
    exact mul_le_mul (pow_le_pow_left_paMinus hab k) hab zero_le zero_le

private lemma lt_of_pow_lt_pow_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {a b : M} {k : ℕ}
    (h : a ^ k < b ^ k) : a < b := by
  by_contra hge
  exact not_lt_of_ge (pow_le_pow_left_paMinus (le_of_not_gt hge) k) h

private lemma one_le_pow_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {c : M} (hc : 1 ≤ c) :
    ∀ j : ℕ, (1 : M) ≤ c ^ j
  | 0 => by simp
  | j + 1 => by
    rw [_root_.pow_succ, ← one_mul (1 : M)]
    exact mul_le_mul (one_le_pow_paMinus hc j) hc zero_le zero_le

private lemma pow_pos_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {c : M} (hc : 0 < c) :
    ∀ j : ℕ, 0 < c ^ j
  | 0 => by simp
  | j + 1 => by rw [_root_.pow_succ]; exact mul_pos (pow_pos_paMinus hc j) hc

private lemma pow_le_pow_right_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {c : M} (hc : 1 ≤ c) {m n : ℕ}
    (hmn : m ≤ n) : c ^ m ≤ c ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  simpa using mul_le_mul_of_nonneg_left (one_le_pow_paMinus hc d) (zero_le : (0 : M) ≤ c ^ m)

private lemma pow_lt_pow_right_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {c : M} (hc : 1 < c) {m n : ℕ}
    (hmn : m < n) : c ^ m < c ^ n := by
  have hc_pos : 0 < c := lt_of_le_of_lt zero_le hc
  have hlt : c ^ m < c ^ (m + 1) := by
    rw [_root_.pow_succ]
    simpa using mul_lt_mul_of_pos_left hc (pow_pos_paMinus hc_pos m)
  exact hlt.trans_le (pow_le_pow_right_paMinus hc.le hmn)

private lemma scaleStepA_mul_scaleStepB_pow_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) (n : ℕ) :
    (scaleStepA c n * scaleStepB c n) ^ (2 ^ (n + 2)) ≤ c ^ ((2 ^ (n + 1) - 1) * 4 + 1) := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  have hA_le : scaleStepA c n ^ (2 ^ n) ≤ c ^ (2 ^ (n + 1) - 1) :=
    (rootFloor_spec (c ^ (2 ^ (n + 1) - 1)) (2 ^ n) (pow_pos zero_lt_two n)).1
  have hB_le : scaleStepB c n ^ (2 ^ (n + 2)) ≤ c :=
    (rootFloor_spec c (2 ^ (n + 2)) (pow_pos zero_lt_two (n + 2))).1
  have hA4 : scaleStepA c n ^ (2 ^ (n + 2)) ≤ c ^ ((2 ^ (n + 1) - 1) * 4) := by
    calc scaleStepA c n ^ (2 ^ (n + 2))
        = (scaleStepA c n ^ (2 ^ n)) ^ 4 := by rw [show 2 ^ (n + 2) = 2 ^ n * 4 by ring, pow_mul]
      _ ≤ (c ^ (2 ^ (n + 1) - 1)) ^ 4 := pow_le_pow_left_paMinus hA_le 4
      _ = c ^ ((2 ^ (n + 1) - 1) * 4) := (pow_mul _ _ _).symm
  calc (scaleStepA c n * scaleStepB c n) ^ (2 ^ (n + 2))
      = scaleStepA c n ^ (2 ^ (n + 2)) * scaleStepB c n ^ (2 ^ (n + 2)) := mul_pow _ _ _
    _ ≤ c ^ ((2 ^ (n + 1) - 1) * 4) * c := mul_le_mul hA4 hB_le zero_le zero_le
    _ = c ^ ((2 ^ (n + 1) - 1) * 4 + 1) := (_root_.pow_succ _ _).symm

/-- For `c ∉ countableCut M`, `scaleStepB c n ∉ countableCut M`. -/
theorem scaleStepB_notMem_countableCut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    scaleStepB c n ∉ countableCut M :=
  rootFloor_notMem_countableCut hc (2 ^ (n + 2)) (pow_pos zero_lt_two (n + 2))

/-- For `c ∉ countableCut M`, `c ≤ scaleStepA c n`. -/
theorem le_scaleStepA {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    c ≤ scaleStepA c n := by
  obtain ⟨h1, hcan, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  have : SuccAddOrder M := hsucc
  have hc1 : (1 : M) < c := by simpa using natCast_lt_of_notMem_countableCut hc 1
  have hexp : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hsucc2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hpow : c ^ (2 ^ n) < (scaleStepA c n + 1) ^ (2 ^ n) :=
    (pow_le_pow_right_paMinus hc1.le hexp).trans_lt
      (rootFloor_spec (c ^ (2 ^ (n + 1) - 1)) (2 ^ n) (pow_pos zero_lt_two n)).2
  exact Order.lt_add_one_iff.mp (lt_of_pow_lt_pow_paMinus hpow)

/-- For `c ∉ countableCut M`, `0 < scaleStepA c n`. -/
theorem scaleStepA_pos {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    0 < scaleStepA c n := by
  have hc0 : (0 : M) < c := by simpa using natCast_lt_of_notMem_countableCut hc 0
  exact hc0.trans_le (le_scaleStepA hc n)

/-- For `c ∉ countableCut M`, `scaleStepA c n * scaleStepB c n < c ^ 2`. -/
theorem scaleStepA_mul_scaleStepB_lt_sq {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    scaleStepA c n * scaleStepB c n < c ^ 2 := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  have hc1 : (1 : M) < c := by simpa using natCast_lt_of_notMem_countableCut hc 1
  have hexp : (2 ^ (n + 1) - 1) * 4 + 1 < 2 * 2 ^ (n + 2) := by
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by norm_num)
    have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega
  have hpow : (scaleStepA c n * scaleStepB c n) ^ (2 ^ (n + 2)) < (c ^ 2) ^ (2 ^ (n + 2)) := by
    rw [← pow_mul]
    exact (scaleStepA_mul_scaleStepB_pow_le c n).trans_lt (pow_lt_pow_right_paMinus hc1 hexp)
  exact lt_of_pow_lt_pow_paMinus hpow

/-- Rapid-growth inequality `5 * (scaleStepA c n * scaleStepB c n) < scaleStepA c (n + 1)` for
`c ∉ countableCut M`. -/
theorem five_mul_scaleStepA_mul_scaleStepB_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    (5 : M) * (scaleStepA c n * scaleStepB c n) < scaleStepA c (n + 1) := by
  obtain ⟨h1, hcan, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  have : SuccAddOrder M := hsucc
  let K : ℕ := 2 ^ (n + 2)
  have hA1 : 1 ≤ scaleStepA c n := by
    simpa only [zero_add] using Order.add_one_le_iff.mpr (scaleStepA_pos hc n)
  have hB_pos : 0 < scaleStepB c n := by
    simpa using natCast_lt_of_notMem_countableCut (scaleStepB_notMem_countableCut hc n) 0
  have hB1 : 1 ≤ scaleStepB c n := by
    simpa only [zero_add] using Order.add_one_le_iff.mpr hB_pos
  have hAB1 : 1 ≤ scaleStepA c n * scaleStepB c n := by
    simpa using mul_le_mul hA1 hB1 zero_le zero_le
  have h56 : (5 : M) * (scaleStepA c n * scaleStepB c n) + 1 ≤
      (6 : M) * (scaleStepA c n * scaleStepB c n) := by
    have heq : (6 : M) * (scaleStepA c n * scaleStepB c n) =
        (5 : M) * (scaleStepA c n * scaleStepB c n) + scaleStepA c n * scaleStepB c n := by ring
    rw [heq]
    exact add_le_add le_rfl hAB1
  have h6c : (6 : M) ^ K ≤ c := by
    simpa [Nat.cast_pow] using (natCast_lt_of_notMem_countableCut hc (6 ^ K)).le
  have hexp_eq : (2 ^ (n + 1) - 1) * 4 + 2 = (2 ^ (n + 2) - 1) * 2 := by
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by norm_num)
    have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega
  have hlhs : ((5 : M) * (scaleStepA c n * scaleStepB c n) + 1) ^ K ≤
      c ^ ((2 ^ (n + 2) - 1) * 2) := by
    calc ((5 : M) * (scaleStepA c n * scaleStepB c n) + 1) ^ K
        ≤ ((6 : M) * (scaleStepA c n * scaleStepB c n)) ^ K := pow_le_pow_left_paMinus h56 K
      _ = (6 : M) ^ K * (scaleStepA c n * scaleStepB c n) ^ K := mul_pow _ _ _
      _ ≤ c * c ^ ((2 ^ (n + 1) - 1) * 4 + 1) :=
          mul_le_mul h6c (scaleStepA_mul_scaleStepB_pow_le c n) zero_le zero_le
      _ = c ^ ((2 ^ (n + 1) - 1) * 4 + 2) := (_root_.pow_succ' _ _).symm
      _ = c ^ ((2 ^ (n + 2) - 1) * 2) := by rw [hexp_eq]
  have hrhs : c ^ ((2 ^ (n + 2) - 1) * 2) < (scaleStepA c (n + 1) + 1) ^ K := by
    have hspec :=
      (rootFloor_spec (c ^ (2 ^ (n + 2) - 1)) (2 ^ (n + 1)) (pow_pos zero_lt_two (n + 1))).2
    have hK : K = 2 ^ (n + 1) * 2 := by change 2 ^ (n + 2) = 2 ^ (n + 1) * 2; ring
    have hsq :
        (c ^ (2 ^ (n + 2) - 1)) ^ 2 < ((scaleStepA c (n + 1) + 1) ^ (2 ^ (n + 1))) ^ 2 := by
      rw [sq, sq]; exact mul_lt_mul'' hspec hspec zero_le zero_le
    rwa [← pow_mul, ← pow_mul, ← hK] at hsq
  exact lt_of_add_lt_add_right (lt_of_pow_lt_pow_paMinus (hlhs.trans_lt hrhs))

/-- In a Polish Borel model of `qIOpenTheory` with Borel `+` and `*`, every `scaleLevelSet c n`
is Borel measurable. -/
theorem measurableSet_scaleLevelSet
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2)
    (c : M) (n : ℕ) :
    MeasurableSet (scaleLevelSet c n) := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  by_cases hA0 : scaleStepA c n = 0
  · have hsub : (scaleLevelSet c n).Subsingleton := by
      rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩; simp [hA0]
    exact hsub.measurableSet
  · have hA_pos : 0 < scaleStepA c n := lt_of_le_of_ne zero_le (Ne.symm hA0)
    have hSm : MeasurableSet {i : M | i < scaleStepB c n} :=
      (measurable_id.prodMk measurable_const) (measurableSet_lt_of_measurable_add hadd)
    have hf_meas : Measurable fun i : M ↦ scaleStepA c n * i :=
      hmul.comp (measurable_const.prodMk measurable_id)
    exact hSm.image_of_measurable_injOn hf_meas
      (strictMono_mul_left_of_pos hA_pos).injective.injOn

/-- For `c ∉ countableCut M`, every `scaleLevelSet c n` is uncountable. -/
theorem not_countable_scaleLevelSet {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    ¬ (scaleLevelSet c n).Countable := by
  obtain ⟨h1, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := hcan
  intro hcnt
  have hinj : Injective fun i : M ↦ scaleStepA c n * i :=
    (strictMono_mul_left_of_pos (scaleStepA_pos hc n)).injective
  obtain ⟨e, he⟩ := hcnt.to_subtype.exists_injective_nat'
  let ψ : {i : M | i < scaleStepB c n} → scaleLevelSet c n :=
    fun x ↦ ⟨scaleStepA c n * x.1, mem_scaleLevelSet_iff.mpr ⟨x.1, x.2, rfl⟩⟩
  have hψ_inj : Injective ψ := fun x y h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
  have hS_cnt : {i : M | i < scaleStepB c n}.Countable :=
    Set.countable_coe_iff.mp ⟨⟨e ∘ ψ, he.comp hψ_inj⟩⟩
  have hIcc_eq : Set.Icc (0 : M) (scaleStepB c n) =
      {i : M | i < scaleStepB c n} ∪ {scaleStepB c n} := by
    ext x
    have hx0 : (0 : M) ≤ x := zero_le
    simp only [mem_Icc, hx0, true_and, mem_union, mem_ofPred_eq, mem_singleton_iff,
      le_iff_lt_or_eq]
  have hB_mem : scaleStepB c n ∈ countableCut M := by
    rw [mem_countableCut_iff, hIcc_eq]
    exact ⟨zero_le, hS_cnt.union (countable_singleton _)⟩
  exact scaleStepB_notMem_countableCut hc n hB_mem

/-- Every element of `scaleLevelSet c n` is strictly less than `c ^ 2` when
`c ∉ countableCut M`. -/
theorem lt_sq_of_mem_scaleLevelSet {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {c : M} (hc : c ∉ countableCut M)
    {n : ℕ} {x : M} (hx : x ∈ scaleLevelSet c n) :
    x < c ^ 2 := by
  obtain ⟨h1, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  obtain ⟨i, hi, rfl⟩ := mem_scaleLevelSet_iff.mp hx
  exact (mul_lt_mul_of_pos_left hi (scaleStepA_pos hc n)).trans
    (scaleStepA_mul_scaleStepB_lt_sq hc n)

/-- For `u < v` in `scaleLevelSet c n` (`c ∉ countableCut M`), their subtraction-free difference
`arithAbsDiff v u` lies in `[scaleStepA c n, scaleStepA c n * scaleStepB c n)`. -/
theorem arithAbsDiff_bounds_of_mem_scaleLevelSet {M : Type*} [CommSemiring M] [LinearOrder M]
    [CanonicallyOrderedAdd M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    {c : M} (hc : c ∉ countableCut M)
    {n : ℕ} {u v : M} (hu : u ∈ scaleLevelSet c n) (hv : v ∈ scaleLevelSet c n) (huv : u < v) :
    scaleStepA c n ≤ arithAbsDiff v u ∧ arithAbsDiff v u < scaleStepA c n * scaleStepB c n := by
  obtain ⟨h1, _, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : SuccAddOrder M := hsucc
  obtain ⟨i, _, rfl⟩ := mem_scaleLevelSet_iff.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_scaleLevelSet_iff.mp hv
  have hA_pos : 0 < scaleStepA c n := scaleStepA_pos hc n
  have hij : i < j := by
    by_contra hji
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hji) hA_pos.le) huv
  let d := arithAbsDiff j i
  have hid : i + d = j := arithAbsDiff_eq_of_ge hij.le
  have hd1 : 1 ≤ d := le_of_add_le_add_left (hid.symm ▸ Order.add_one_le_iff.mpr hij)
  have hdB : d < scaleStepB c n := (hid ▸ le_add_self).trans_lt hj
  have hdiff_eq :
      arithAbsDiff (scaleStepA c n * j) (scaleStepA c n * i) = scaleStepA c n * d := by
    have h1' := arithAbsDiff_eq_of_ge huv.le
    have h2' : scaleStepA c n * i + scaleStepA c n * d = scaleStepA c n * j := by
      rw [← mul_add, hid]
    exact add_left_cancel (h1'.trans h2'.symm)
  rw [hdiff_eq]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hd1 hA_pos.le,
    mul_lt_mul_of_pos_left hdB hA_pos⟩

end ScaleLevelSets

/-! ### 5. Non-Right-Isolated Evaluation Point on Cantor Space -/

section RightAccumulation

/-- Every function `ψ : (ℕ → Bool) → M` into a second-countable metric space admits an evaluation
point `t : ℕ → Bool` that is a right-accumulation point with respect to `toLex`. -/
theorem exists_not_right_isolated_eval {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    (ψ : (ℕ → Bool) → M) :
    ∃ t : ℕ → Bool, ∀ k : ℕ, ∃ u : ℕ → Bool,
      toLex t < toLex u ∧ dist (ψ t) (ψ u) < (2 : ℝ)⁻¹ ^ k := by
  by_contra hno
  push Not at hno
  classical
  have : Nonempty M := ⟨ψ (fun _ ↦ false)⟩
  let a : ℕ → M := TopologicalSpace.denseSeq M
  have ha_dense : DenseRange a := TopologicalSpace.denseRange_denseSeq M
  let kFn : (ℕ → Bool) → ℕ := fun t ↦ (hno t).choose
  have hkFn : ∀ t u : ℕ → Bool, toLex t < toLex u → (2 : ℝ)⁻¹ ^ kFn t ≤ dist (ψ t) (ψ u) :=
    fun t ↦ (hno t).choose_spec
  have hex_i : ∀ t : ℕ → Bool, ∃ i : ℕ, dist (ψ t) (a i) < (2 : ℝ)⁻¹ ^ (kFn t + 1) := fun t ↦
    Metric.mem_closure_range_iff.mp (ha_dense.closure_eq ▸ mem_univ (ψ t)) _
      (pow_pos (by norm_num) _)
  let iFn : (ℕ → Bool) → ℕ := fun t ↦ (hex_i t).choose
  have hiFn : ∀ t : ℕ → Bool, dist (ψ t) (a (iFn t)) < (2 : ℝ)⁻¹ ^ (kFn t + 1) :=
    fun t ↦ (hex_i t).choose_spec
  let Φ : (ℕ → Bool) → ℕ × ℕ := fun t ↦ (iFn t, kFn t)
  have hΦ_inj : Injective Φ := fun t₁ t₂ hΦ ↦ by
    by_contra hne
    have hi_eq : iFn t₁ = iFn t₂ := congrArg Prod.fst hΦ
    have hk_eq : kFn t₁ = kFn t₂ := congrArg Prod.snd hΦ
    have hsum : dist (ψ t₁) (a (iFn t₁)) + dist (ψ t₂) (a (iFn t₁)) < (2 : ℝ)⁻¹ ^ kFn t₁ := by
      have hd1 := hiFn t₁
      have hd2 := hiFn t₂
      rw [← hi_eq, ← hk_eq] at hd2
      have hhalf : (2 : ℝ)⁻¹ ^ (kFn t₁ + 1) + (2 : ℝ)⁻¹ ^ (kFn t₁ + 1) = (2 : ℝ)⁻¹ ^ kFn t₁ := by
        rw [_root_.pow_succ]; ring
      linarith
    have htri : dist (ψ t₁) (ψ t₂) < (2 : ℝ)⁻¹ ^ kFn t₁ :=
      (dist_triangle_right (ψ t₁) (ψ t₂) (a (iFn t₁))).trans_lt hsum
    rcases lt_or_gt_of_ne (show toLex t₁ ≠ toLex t₂ from fun h ↦ hne (ofLex.injective h))
        with hlt | hgt
    · exact not_le_of_gt htri (hkFn t₁ t₂ hlt)
    · have hge := hkFn t₂ t₁ hgt
      rw [← hk_eq, dist_comm] at hge
      exact not_le_of_gt htri hge
  obtain ⟨e, he⟩ := (inferInstance : Countable (ℕ × ℕ)).exists_injective_nat'
  exact not_countable_cantor ⟨⟨e ∘ Φ, he.comp hΦ_inj⟩⟩

end RightAccumulation

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `arithModOp`, `pow2`, `rootFloor`, and `countableCut` on `ℕ`. -/
theorem borelOrder_nat_witness :
    arithModOp (17 : ℕ) 5 = 2 ∧
    pow2 (4 : ℕ) = 16 ∧
    rootFloor (20 : ℕ) 2 (by norm_num) = 4 ∧
    countableCut ℕ = Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (arithModOp_eq_iff (17 : ℕ) 5 2 (by norm_num)).mpr ⟨by norm_num, 3, by norm_num⟩
  · simpa using (pow2_natCast (M := ℕ) 4)
  · have hspec := rootFloor_spec (20 : ℕ) 2 (by norm_num)
    have hle : rootFloor (20 : ℕ) 2 (by norm_num) < 5 := by
      by_contra hge
      have h5 : 25 ≤ rootFloor (20 : ℕ) 2 (by norm_num) ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
      omega
    have hge : 4 ≤ rootFloor (20 : ℕ) 2 (by norm_num) := by
      by_contra hlt
      have hr1 : rootFloor (20 : ℕ) 2 (by norm_num) + 1 ≤ 4 := by omega
      have h4 : (rootFloor (20 : ℕ) 2 (by norm_num) + 1) ^ 2 ≤ 16 := Nat.pow_le_pow_left hr1 2
      omega
    omega
  · ext n
    exact ⟨fun _ ↦ trivial, fun _ ↦ natCast_mem_countableCut (M := ℕ) n⟩

end Witnesses

end Papers.arxiv_2311_13699
