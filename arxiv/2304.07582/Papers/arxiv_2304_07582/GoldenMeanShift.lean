module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2304_07582.EntropySpectrum

import Mathlib.Data.ZMod.Basic
import TauCeti.MeasureTheory.Group.Foelner.Int

/-!
# Two-Sided Golden Mean Shift, Periodic Necessity, and Strict Spectrum Inclusion

This module formalizes the two-sided golden mean shift on `Multiplicative ℤ` and its Fibonacci
block-complexity formula, the irrationality of positive integer powers of the golden ratio and
obstruction `Real.log Real.goldenRatio ∉ ratLogSet`, the periodic-group and locally-finite
necessary conditions from `sftEntropySet G ⊆ ratLogSet`, and the strict inclusion
`sftEntropySet (Multiplicative (ℕ →₀ ZMod 2)) ⊂ sftEntropySet (Multiplicative ℤ)` from Raymond's
*Shifts of Finite Type on Locally Finite Groups* (`main.tex`,
`arXiv:2304.07582`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07582».mulIntGoldenMeanPattern`,
  `Papers.«arxiv-2304.07582».mulIntGoldenMeanShift`,
  `Papers.«arxiv-2304.07582».topEntropy_mulIntGoldenMeanShift`, and
  `Papers.«arxiv-2304.07582».log_goldenRatio_mem_sftEntropySet_multiplicative_int`: the two-sided
  golden mean SFT on `Multiplicative ℤ → Bool` and its topological entropy
  `Real.log Real.goldenRatio`.
* `Papers.«arxiv-2304.07582».irrational_goldenRatio_pow`,
  `Papers.«arxiv-2304.07582».log_goldenRatio_notMem_ratLogSet`,
  `Papers.«arxiv-2304.07582».sftEntropySet_multiplicative_int_subset_of_not_isMulTorsion`,
  `Papers.«arxiv-2304.07582».isMulTorsion_of_sftEntropySet_subset_ratLogSet`, and
  `Papers.«arxiv-2304.07582».isLocallyFinite_of_isLocallyTypical_of_sftEntropySet_subset_ratLogSet`:
  irrationality of $\varphi^m$ ($m > 0$), non-membership $\log \varphi \notin \mathbb{Q}^+_{\log}$,
  torsion necessity from $\mathcal{E}(G) \subseteq \mathbb{Q}^+_{\log}$, and local finiteness for
  locally typical groups.
* `Papers.«arxiv-2304.07582».ratLogSet_subset_sftEntropySet_multiplicative_int` and
  `Papers.«arxiv-2304.07582».sftEntropySet_multiplicative_finsupp_zmod_two_ssubset`: realization of
  `ratLogSet` via modular counter SFTs on `Multiplicative ℤ` and strict inclusion
  $\mathcal{E}(\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \subsetneq
  \mathcal{E}(\mathbb{Z})$.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 1, lines 34--42: `ratLogSet_subset_sftEntropySet_multiplicative_int`,
    `sftEntropySet_multiplicative_finsupp_zmod_two_ssubset`.
  - Section 4.2.3 (`\label{LF-sft_ent}`), `\label{LF:ent_imp_per}` (lines 1039--1053):
    `mulIntGoldenMeanShift`, `topEntropy_mulIntGoldenMeanShift`, `irrational_goldenRatio_pow`,
    `log_goldenRatio_notMem_ratLogSet`, `isMulTorsion_of_sftEntropySet_subset_ratLogSet`,
    `isLocallyFinite_of_isLocallyTypical_of_sftEntropySet_subset_ratLogSet`.
  - Section 5 (`\label{FR}`), line 1129:
    `sftEntropySet_multiplicative_int_subset_of_not_isMulTorsion`.

-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open SymbolicDynamics FullShift Filter Set
open scoped BigOperators Pointwise symmDiff Topology

/-! ### 1. Two-sided golden mean shift on `Multiplicative ℤ` and Fibonacci block complexity -/

section GoldenMeanShift

/-- The forbidden pattern `true` at both `1` and `Multiplicative.ofAdd 1` on `Multiplicative ℤ`. -/
def mulIntGoldenMeanPattern : Pattern Bool (Multiplicative ℤ) where
  config g := decide (g = 1 ∨ g = Multiplicative.ofAdd (1 : ℤ))
  support := {1, Multiplicative.ofAdd (1 : ℤ)}
  condition g hg := decide_eq_false (by simpa using hg)

/-- Definitional characterization of `mulIntGoldenMeanPattern`. -/
theorem mulIntGoldenMeanPattern_def :
    mulIntGoldenMeanPattern.support = ({1, Multiplicative.ofAdd (1 : ℤ)} : Finset _) ∧
      ∀ g : Multiplicative ℤ,
        mulIntGoldenMeanPattern.config g = decide (g = 1 ∨ g = Multiplicative.ofAdd (1 : ℤ)) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem mulIntGoldenMeanPattern_support :
    mulIntGoldenMeanPattern.support = ({1, Multiplicative.ofAdd (1 : ℤ)} : Finset _) := by rfl

@[simp, grind =]
theorem mulIntGoldenMeanPattern_config (g : Multiplicative ℤ) :
    mulIntGoldenMeanPattern.config g = decide (g = 1 ∨ g = Multiplicative.ofAdd (1 : ℤ)) := by rfl

/-- The **two-sided golden mean shift** on `Multiplicative ℤ → Bool`, forbidding adjacent `true`
symbols at `m` and `m + 1`. -/
def mulIntGoldenMeanShift : MulSubshift Bool (Multiplicative ℤ) :=
  MulSubshift.ofForbidden {mulIntGoldenMeanPattern}

/-- Definitional expansion of `mulIntGoldenMeanShift`. -/
theorem mulIntGoldenMeanShift_def :
    mulIntGoldenMeanShift = MulSubshift.ofForbidden {mulIntGoldenMeanPattern} := by rfl

@[simp, grind =]
theorem mem_mulIntGoldenMeanShift_iff {x : Multiplicative ℤ → Bool} :
    x ∈ mulIntGoldenMeanShift ↔
      ∀ m : ℤ, ¬ (x (Multiplicative.ofAdd m) = true ∧
        x (Multiplicative.ofAdd (m + 1)) = true) := by
  simp only [mulIntGoldenMeanShift, MulSubshift.mem_ofForbidden_iff, Set.mem_singleton_iff,
    forall_eq, Pattern.mulOccursInAt_iff, mulIntGoldenMeanPattern_support, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, mul_one, mulIntGoldenMeanPattern_config,
    true_or, or_true, decide_true]
  exact ⟨fun h m ↦ by simpa only [← ofAdd_add] using h (Multiplicative.ofAdd m),
    fun h g ↦ by rw [← ofAdd_toAdd g, ← ofAdd_add]; exact h g.toAdd⟩

/-- `mulIntGoldenMeanShift` is a subshift of finite type. -/
theorem mulIntGoldenMeanShift_isOfFiniteType : mulIntGoldenMeanShift.IsOfFiniteType :=
  ⟨{mulIntGoldenMeanPattern}, by simp [mulIntGoldenMeanShift]⟩

/-- `mulIntGoldenMeanShift` is nonempty (containing the all-`false` configuration). -/
theorem mulIntGoldenMeanShift_nonempty :
    (mulIntGoldenMeanShift : Set (Multiplicative ℤ → Bool)).Nonempty :=
  ⟨fun _ ↦ false, by simp⟩

private def mulIntInterval (k : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.range (k + 1)).image fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)

private lemma mulIntInterval_eq_image_Icc (k : ℕ) :
    mulIntInterval k = (Finset.Icc (0 : ℤ) (k : ℤ)).image Multiplicative.ofAdd := by
  ext g
  simp only [mulIntInterval, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨n, _, hg⟩ ↦ ⟨(n : ℤ), ⟨Int.natCast_nonneg n, by omega⟩, hg⟩,
    fun ⟨z, _, hg⟩ ↦ ⟨z.toNat, by omega, (congrArg Multiplicative.ofAdd (by omega)).trans hg⟩⟩

private lemma card_mulIntInterval (k : ℕ) : (mulIntInterval k).card = k + 1 := by
  have hinj : Function.Injective (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (Multiplicative.ofAdd.injective h)
  rw [mulIntInterval, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma mem_mulIntInterval_iff {k : ℕ} {g : Multiplicative ℤ} :
    g ∈ mulIntInterval k ↔ 0 ≤ g.toAdd ∧ g.toAdd < (k + 1 : ℤ) := by
  rw [mulIntInterval_eq_image_Icc, Finset.mem_image]
  refine ⟨?_, fun ⟨h0, _⟩ ↦ ⟨g.toAdd, Finset.mem_Icc.mpr ⟨h0, by omega⟩, ofAdd_toAdd g⟩⟩
  rintro ⟨z, hz, rfl⟩
  rw [Finset.mem_Icc] at hz; simp only [toAdd_ofAdd]; omega

private lemma isRightFoelnerSeq_mulIntInterval : IsRightFoelnerSeq mulIntInterval := by
  rw [isRightFoelnerSeq_iff_finset]
  refine ⟨fun k ↦ ⟨1, mem_mulIntInterval_iff.mpr ⟨le_rfl, by positivity⟩⟩, fun g ↦ ?_⟩
  have hratio : ∀ k : ℕ,
      ((((mulIntInterval k).image (· * g)) ∆ mulIntInterval k).card : ℝ) /
        ((mulIntInterval k).card : ℝ) =
      ((((Finset.Icc (0 : ℤ) (k : ℤ)).image (g.toAdd + ·)) ∆
        Finset.Icc (0 : ℤ) (k : ℤ)).card : ℝ) /
        ((Finset.Icc (0 : ℤ) (k : ℤ)).card : ℝ) := fun k ↦ by
    have htrans : (mulIntInterval k).image (· * g) =
        ((Finset.Icc (0 : ℤ) (k : ℤ)).image (g.toAdd + ·)).image Multiplicative.ofAdd := by
      rw [mulIntInterval_eq_image_Icc, Finset.image_image, Finset.image_image]
      refine congrArg (Finset.image · (Finset.Icc (0 : ℤ) (k : ℤ))) (funext fun z ↦ ?_)
      simp only [Function.comp_apply]; rw [← ofAdd_toAdd g, ← ofAdd_add, toAdd_ofAdd, add_comm]
    rw [htrans, mulIntInterval_eq_image_Icc,
      ← Finset.image_symmDiff _ _ Multiplicative.ofAdd.injective,
      Finset.card_image_of_injective _ Multiplicative.ofAdd.injective,
      Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
  simp_rw [hratio]
  exact Int.tendsto_card_image_add_left_Icc_symmDiff_div_card g.toAdd

private lemma topEntropy_eq_of_interval_bounds {A : Type*} [TopologicalSpace A] [Finite A]
    (X : MulSubshift A (Multiplicative ℤ)) {m : ℕ} (hm : 0 < m) {b C : ℝ}
    (hb : 0 < b) (hC : 0 < C)
    (hbounds : ∀ L : ℕ,
      b ^ (L + 1) ≤ (Nat.card (admissibleBlocks (X : Set (Multiplicative ℤ → A))
        (mulIntInterval ((L + 1) * m - 1))) : ℝ) ∧
      (Nat.card (admissibleBlocks (X : Set (Multiplicative ℤ → A))
        (mulIntInterval ((L + 1) * m - 1))) : ℝ) ≤ C * b ^ (L + 1)) :
    X.topEntropy = Real.log b / (m : ℝ) := by
  let XS : Set (Multiplicative ℤ → A) := X
  have hidx_card : ∀ L : ℕ, (mulIntInterval ((L + 1) * m - 1)).card = (L + 1) * m := fun L ↦ by
    rw [card_mulIntInterval]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos L) hm)
  have hidx_atTop : Tendsto (fun L : ℕ ↦ (L + 1) * m - 1) atTop atTop :=
    tendsto_atTop_mono (fun L ↦ by
      have := Nat.le_mul_of_pos_right (L + 1) hm; dsimp only [id]; omega) tendsto_id
  have htend_X :=
    (X.tendsto_topEntropy_of_isRightFoelnerSeq isRightFoelnerSeq_mulIntInterval).comp hidx_atTop
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlower : ∀ L : ℕ, Real.log b / (m : ℝ) ≤
      Real.log (Nat.card (admissibleBlocks XS (mulIntInterval ((L + 1) * m - 1)))) /
        ((mulIntInterval ((L + 1) * m - 1)).card : ℝ) := fun L ↦ by
    rw [hidx_card L]; obtain ⟨hl, _⟩ := hbounds L
    have hlog := Real.log_le_log (pow_pos hb _) hl; rw [Real.log_pow] at hlog
    have hL_pos : (0 : ℝ) < (L + 1 : ℕ) := by positivity
    have heq : Real.log b / (m : ℝ) = ((L + 1 : ℕ) : ℝ) * Real.log b / (((L + 1) * m : ℕ) : ℝ) := by
      push_cast; field_simp [hL_pos.ne', hm_real.ne']
    exact heq.trans_le (div_le_div_of_nonneg_right hlog (by positivity))
  have hupper : ∀ L : ℕ,
      Real.log (Nat.card (admissibleBlocks XS (mulIntInterval ((L + 1) * m - 1)))) /
        ((mulIntInterval ((L + 1) * m - 1)).card : ℝ) ≤
      Real.log b / (m : ℝ) + Real.log C / (((L + 1 : ℕ) : ℝ) * (m : ℝ)) := fun L ↦ by
    rw [hidx_card L]; obtain ⟨hl, hu⟩ := hbounds L
    have hlog := Real.log_le_log ((pow_pos hb _).trans_le hl) hu
    rw [Real.log_mul hC.ne' (pow_pos hb _).ne', Real.log_pow] at hlog
    have hL_pos : (0 : ℝ) < (L + 1 : ℕ) := by positivity
    refine (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq ?_
    push_cast; field_simp [hL_pos.ne', hm_real.ne']; ring
  have hlim_rhs : Tendsto
      (fun L : ℕ ↦ Real.log b / (m : ℝ) + Real.log C / (((L + 1 : ℕ) : ℝ) * (m : ℝ)))
      atTop (𝓝 (Real.log b / (m : ℝ))) := by
    have h1 : Tendsto (fun L : ℕ ↦ ((L + 1 : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (h1.atTop_mul_const hm_real))
  exact tendsto_nhds_unique htend_X
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hlower hupper)

private abbrev IsNoAdjTrue {m : ℕ} (w : Fin m → Bool) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < m) → ¬ (w ⟨i, Nat.lt_of_succ_lt hi⟩ = true ∧ w ⟨i + 1, hi⟩ = true)

private def noAdjTrueStepEquiv (m : ℕ) :
    {w : Fin (m + 2) → Bool // IsNoAdjTrue w} ≃
      {u : Fin (m + 1) → Bool // IsNoAdjTrue u} ⊕ {v : Fin m → Bool // IsNoAdjTrue v} where
  toFun w :=
    if w.1 ⟨m + 1, by omega⟩ = false then
      Sum.inl ⟨fun j ↦ w.1 ⟨j.1, by omega⟩, fun i hi ↦ w.2 i (by omega)⟩
    else
      Sum.inr ⟨fun j ↦ w.1 ⟨j.1, by omega⟩, fun i hi ↦ w.2 i (by omega)⟩
  invFun
    | Sum.inl u =>
      ⟨fun j ↦ if hj : j.1 < m + 1 then u.1 ⟨j.1, hj⟩ else false, fun i _ ↦ by
        by_cases hlt : i + 1 < m + 1
        · have hi' : i < m + 1 := by omega
          simpa only [hi', hlt, ↓reduceDIte] using u.2 i hlt
        · simp [hlt]⟩
    | Sum.inr v =>
      ⟨fun j ↦ if hj : j.1 < m then v.1 ⟨j.1, hj⟩ else decide (j.1 = m + 1), fun i _ ↦ by
        by_cases hlt : i + 1 < m
        · have hi' : i < m := by omega
          simpa only [hi', hlt, ↓reduceDIte] using v.2 i hlt
        · rintro ⟨h0, h1⟩; dsimp only at h0 h1
          by_cases hi' : i < m
          · rw [dite_eq_right hlt] at h1; have := of_decide_eq_true h1; omega
          · rw [dite_eq_right hi'] at h0; have := of_decide_eq_true h0; omega⟩
  left_inv w := Subtype.ext <| by
    dsimp only
    by_cases hlast : w.1 ⟨m + 1, by omega⟩ = false
    · rw [ite_eq_left hlast]; dsimp only; funext j; have := j.2
      by_cases hj : j.1 < m + 1
      · exact dite_eq_left hj
      · rw [dite_eq_right hj, show j = ⟨m + 1, by omega⟩ from Fin.ext (by dsimp only; omega), hlast]
    · rw [ite_eq_right hlast]; dsimp only
      have hlast_true : w.1 ⟨m + 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hlast
      have hprev_false : w.1 ⟨m, by omega⟩ = false := by
        cases hm_val : w.1 ⟨m, by omega⟩
        · rfl
        · exact (w.2 m (by omega) ⟨hm_val, hlast_true⟩).elim
      funext j; have := j.2
      by_cases hj : j.1 < m
      · exact dite_eq_left hj
      · rw [dite_eq_right hj]
        by_cases hj_m : j.1 = m
        · have hjeq : j = ⟨m, by omega⟩ := Fin.ext hj_m
          rw [hjeq, hprev_false]; exact decide_eq_false (by omega)
        · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq, hlast_true]; exact decide_eq_true (by omega)
  right_inv
    | Sum.inl u => by
      simp only [lt_irrefl (m + 1), ↓reduceDIte, ↓reduceIte]
      congr 1; exact Subtype.ext (funext fun j ↦ dite_eq_left j.2)
    | Sum.inr v => by
      have hn : ¬ (m + 1 < m) := by omega
      simp only [hn, decide_true, Bool.true_eq_false, ↓reduceDIte, ↓reduceIte]
      congr 1; exact Subtype.ext (funext fun j ↦ dite_eq_left j.2)

private lemma natCard_noAdjTrue : ∀ m : ℕ, Nat.card {w : Fin m → Bool // IsNoAdjTrue w} =
    Nat.fib (m + 2)
  | 0 => by
    let instUniq : Unique {w : Fin 0 → Bool // IsNoAdjTrue w} :=
      ⟨⟨Fin.elim0, fun _ hi ↦ by omega⟩, fun w ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    rw [Nat.card_unique]; rfl
  | 1 => by
    refine (Nat.card_congr
      ({ toFun := fun w ↦ w.1 (0 : Fin 1)
         invFun := fun b ↦ ⟨fun _ ↦ b, fun _ hi ↦ by omega⟩
         left_inv := fun w ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
         right_inv := fun _ ↦ rfl } : {w : Fin 1 → Bool // IsNoAdjTrue w} ≃ Bool)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]; rfl
  | m + 2 => by
    rw [Nat.card_congr (noAdjTrueStepEquiv m), Nat.card_sum, natCard_noAdjTrue (m + 1),
      natCard_noAdjTrue m, add_comm]
    exact (Nat.fib_add_two (n := m + 2)).symm

private lemma natCard_admissibleBlocks_mulIntGoldenMeanShift (k : ℕ) :
    Nat.card (admissibleBlocks (mulIntGoldenMeanShift : Set (Multiplicative ℤ → Bool))
      (mulIntInterval k)) = Nat.fib (k + 3) := by
  have hmem : ∀ i : Fin (k + 1), Multiplicative.ofAdd (i.1 : ℤ) ∈ mulIntInterval k := fun i ↦ by
    rw [mem_mulIntInterval_iff, toAdd_ofAdd]; exact ⟨Int.natCast_nonneg i.1, by exact_mod_cast i.2⟩
  let e : admissibleBlocks (mulIntGoldenMeanShift : Set (Multiplicative ℤ → Bool))
      (mulIntInterval k) ≃ {w : Fin (k + 1) → Bool // IsNoAdjTrue w} :=
    { toFun := fun b ↦ ⟨fun i ↦ b.1 ⟨Multiplicative.ofAdd (i.1 : ℤ), hmem i⟩, fun i hi ↦ by
        rcases mem_admissibleBlocks_iff.mp b.2 with ⟨x, hx, hxb⟩; rw [← hxb]
        simpa only [Nat.cast_add, Nat.cast_one] using
          mem_mulIntGoldenMeanShift_iff.mp hx (i : ℤ)⟩
      invFun := fun w ↦
        ⟨fun u ↦ w.1 ⟨u.1.toAdd.toNat, by have := mem_mulIntInterval_iff.mp u.2; omega⟩, by
          let x : Multiplicative ℤ → Bool := fun g ↦
            if hg : 0 ≤ g.toAdd ∧ g.toAdd < (k + 1 : ℤ) then w.1 ⟨g.toAdd.toNat, by omega⟩
            else false
          refine mem_admissibleBlocks_iff.mpr ⟨x, mem_mulIntGoldenMeanShift_iff.mpr fun m ↦ ?_, ?_⟩
          · intro ⟨hm0, hm1⟩; dsimp only [x, toAdd_ofAdd] at hm0 hm1
            by_cases h0 : 0 ≤ m ∧ m < (k + 1 : ℤ)
            · rw [dite_eq_left h0] at hm0
              by_cases h1 : 0 ≤ m + 1 ∧ m + 1 < (k + 1 : ℤ)
              · rw [dite_eq_left h1] at hm1
                have hi : m.toNat + 1 < k + 1 := by omega
                have hidx : (⟨(m + 1).toNat, by omega⟩ : Fin (k + 1)) = ⟨m.toNat + 1, hi⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hidx] at hm1; exact w.2 m.toNat hi ⟨hm0, hm1⟩
              · rw [dite_eq_right h1] at hm1; exact Bool.false_ne_true hm1
            · rw [dite_eq_right h0] at hm0; exact Bool.false_ne_true hm0
          · funext u; exact dite_eq_left (mem_mulIntInterval_iff.mp u.2)⟩
      left_inv := fun b ↦ Subtype.ext <| funext fun u ↦ congrArg b.1 <| Subtype.ext <| by
        change Multiplicative.ofAdd ((u.1.toAdd.toNat : ℤ)) = u.1
        rw [Int.toNat_of_nonneg (mem_mulIntInterval_iff.mp u.2).1, ofAdd_toAdd]
      right_inv := fun w ↦ Subtype.ext <| funext fun i ↦ congrArg w.1 <| Fin.ext <| by
        change (Multiplicative.toAdd (Multiplicative.ofAdd (i.1 : ℤ))).toNat = i.1
        rw [toAdd_ofAdd, Int.toNat_natCast] }
  exact (Nat.card_congr e).trans (natCard_noAdjTrue (k + 1))

private lemma goldenRatio_pow_bounds_fib (L : ℕ) :
    Real.goldenRatio ^ (L + 1) ≤ (Nat.fib (L + 3) : ℝ) ∧
      (Nat.fib (L + 3) : ℝ) ≤ Real.goldenRatio ^ 2 * Real.goldenRatio ^ (L + 1) := by
  have hfib1 : (Nat.fib (L + 2) : ℝ) = (Nat.fib L : ℝ) + (Nat.fib (L + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hfib2 : (Nat.fib (L + 3) : ℝ) = (Nat.fib (L + 1) : ℝ) + (Nat.fib (L + 2) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hid1 := Real.goldenRatio_mul_fib_succ_add_fib L
  have hid2 := Real.goldenRatio_mul_fib_succ_add_fib (L + 2)
  have hle1 :=
    mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le (Nat.cast_nonneg (Nat.fib (L + 1)))
  have hle2 :=
    mul_le_mul_of_nonneg_right Real.one_lt_goldenRatio.le (Nat.cast_nonneg (Nat.fib (L + 3)))
  have hnn : (0 : ℝ) ≤ (Nat.fib (L + 2) : ℝ) := Nat.cast_nonneg _
  have hpow : Real.goldenRatio ^ (L + 3) = Real.goldenRatio ^ 2 * Real.goldenRatio ^ (L + 1) := by
    ring
  exact ⟨by linarith, by linarith⟩

/-- The topological entropy of `mulIntGoldenMeanShift` equals `Real.log Real.goldenRatio`. -/
theorem topEntropy_mulIntGoldenMeanShift :
    mulIntGoldenMeanShift.topEntropy = Real.log Real.goldenRatio := by
  have hent := topEntropy_eq_of_interval_bounds mulIntGoldenMeanShift Nat.one_pos
    Real.goldenRatio_pos (pow_pos Real.goldenRatio_pos 2) fun L ↦ by
      rw [show (L + 1) * 1 - 1 = L by omega, natCard_admissibleBlocks_mulIntGoldenMeanShift L]
      exact goldenRatio_pow_bounds_fib L
  simpa using hent

/-- `Real.log Real.goldenRatio` belongs to `sftEntropySet (Multiplicative ℤ)`. -/
theorem log_goldenRatio_mem_sftEntropySet_multiplicative_int :
    Real.log Real.goldenRatio ∈ sftEntropySet (Multiplicative ℤ) :=
  mem_sftEntropySet_iff.mpr ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    mulIntGoldenMeanShift, mulIntGoldenMeanShift_isOfFiniteType, mulIntGoldenMeanShift_nonempty,
    topEntropy_mulIntGoldenMeanShift⟩

end GoldenMeanShift

/-! ### 2. Irrationality of $\varphi^m$ and periodic / locally finite necessity -/

section TorsionAndLocallyFiniteNecessity

/-- Every positive integer power `Real.goldenRatio ^ m` (`0 < m`) is irrational. -/
theorem irrational_goldenRatio_pow {m : ℕ} (hm : 0 < m) : Irrational (Real.goldenRatio ^ m) := by
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one] at hr
  have hfib_id := Real.goldenRatio_mul_fib_succ_add_fib k
  have hfib_pos : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos k))
  let q : ℚ := (r - (Nat.fib k : ℚ)) / (Nat.fib (k + 1) : ℚ)
  have hq : (q : ℝ) = Real.goldenRatio := by
    dsimp only [q]; push_cast; rw [div_eq_iff hfib_pos.ne']; linarith
  exact Real.goldenRatio_irrational ⟨q, hq⟩

/-- `Real.log Real.goldenRatio` does not belong to `ratLogSet`: no positive integer power of the
golden ratio is an integer. -/
theorem log_goldenRatio_notMem_ratLogSet : Real.log Real.goldenRatio ∉ ratLogSet := by
  intro hmem
  rcases mem_ratLogSet_iff.mp hmem with ⟨n, m, hn, hm, heq⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_eq : Real.log (Real.goldenRatio ^ m) = Real.log (n : ℝ) := by
    rw [Real.log_pow, heq, mul_div_cancel₀ _ hm_pos.ne']
  have hpow_eq : Real.goldenRatio ^ m = (n : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos Real.goldenRatio_pos _))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hn)) hlog_eq
  exact irrational_goldenRatio_pow hm ⟨(n : ℚ), by simpa using hpow_eq.symm⟩

private def mulIntEquivZPowers {G : Type*} [Group G] {g : G} (hg : ¬ IsOfFinOrder g) :
    Multiplicative ℤ ≃* Subgroup.zpowers g :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨g ^ x.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨x.toAdd, rfl⟩⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun x y ↦ Subtype.ext (by simp [toAdd_mul, zpow_add]) } :
      Multiplicative ℤ →* Subgroup.zpowers g)
    ⟨fun x y hxy ↦ by
      have hpow : g ^ x.toAdd = g ^ y.toAdd := congrArg Subtype.val hxy
      by_contra hne
      have hne_add : x.toAdd ≠ y.toAdd := fun h ↦ hne (Multiplicative.toAdd.injective h)
      have hdiff_pos : 0 < (x.toAdd - y.toAdd).natAbs :=
        Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_add)
      have hpow_one : g ^ (x.toAdd - y.toAdd).natAbs = 1 := by
        have hzpow : g ^ (x.toAdd - y.toAdd) = 1 := by rw [zpow_sub, hpow, mul_inv_cancel]
        rcases Int.natAbs_eq (x.toAdd - y.toAdd) with habs | habs
        · exact zpow_natCast g (x.toAdd - y.toAdd).natAbs ▸ habs ▸ hzpow
        · exact inv_eq_one.mp (by rw [← zpow_natCast, ← zpow_neg, ← habs, hzpow])
      exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hdiff_pos, hpow_one⟩),
    fun ⟨_, k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, Subtype.ext (by simpa using hk)⟩⟩

/-- For any non-torsion group `G`, the entire integer SFT entropy spectrum
`sftEntropySet (Multiplicative ℤ)` embeds into `sftEntropySet G` via free extension from an
infinite cyclic subgroup. -/
theorem sftEntropySet_multiplicative_int_subset_of_not_isMulTorsion {G : Type*} [Group G]
    (h : ¬ IsMulTorsion G) : sftEntropySet (Multiplicative ℤ) ⊆ sftEntropySet G := by
  obtain ⟨g, hg⟩ := (not_isMulTorsion_iff G).mp h
  intro r hr
  rw [sftEntropySet_congr (mulIntEquivZPowers hg)] at hr
  rcases mem_sftEntropySet_iff.mp hr with ⟨A, tA, dA, fA, iA, Y, hYsft, hYne, hYent⟩
  exact mem_sftEntropySet_iff.mpr ⟨A, tA, dA, fA, iA, freeExtension Y,
    isOfFiniteType_freeExtension hYsft, freeExtension_nonempty_iff.mpr hYne,
    (topEntropy_freeExtension hYne).trans hYent⟩

/-- **Periodic-group necessary condition**: if `sftEntropySet G ⊆ ratLogSet`, then `G` is a
torsion group (`IsMulTorsion G`). -/
theorem isMulTorsion_of_sftEntropySet_subset_ratLogSet {G : Type*} [Group G]
    (h : sftEntropySet G ⊆ ratLogSet) : IsMulTorsion G := by
  by_contra hnot
  exact log_goldenRatio_notMem_ratLogSet
    (h (sftEntropySet_multiplicative_int_subset_of_not_isMulTorsion hnot
      log_goldenRatio_mem_sftEntropySet_multiplicative_int))

/-- **Characterization direction for locally typical groups**: if `G` is locally typical and
`sftEntropySet G ⊆ ratLogSet`, then `G` is locally finite. -/
theorem isLocallyFinite_of_isLocallyTypical_of_sftEntropySet_subset_ratLogSet {G : Type*}
    [Group G] (htyp : IsLocallyTypical G) (hent : sftEntropySet G ⊆ ratLogSet) :
    TauCeti.Group.IsLocallyFinite G :=
  ⟨fun s hs ↦ by
    rw [← hs.coe_toFinset]
    exact (isTypical_iff_finite_or_not_isMulTorsion.mp
      (isLocallyTypical_iff.mp htyp hs.toFinset)).resolve_right
      (not_not.mpr ((isMulTorsion_of_sftEntropySet_subset_ratLogSet hent).subgroup _))⟩

end TorsionAndLocallyFiniteNecessity

/-! ### 3. Modular counter SFTs on `Multiplicative ℤ` and strict spectrum inclusion -/

section ModCounterAndStrictInclusion

private def validModStep (m n : ℕ) (a b : ZMod m × Fin n) : Prop :=
  b.1 = a.1 + 1 ∧ (b.1 ≠ 0 → b.2 = a.2)

private def modCounterShift (m n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod m × Fin n)] [DiscreteTopology (ZMod m × Fin n)] :
    MulSubshift (ZMod m × Fin n) (Multiplicative ℤ) :=
  let W : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd (1 : ℤ)}
  MulSubshift.ofForbidden
    {p | p.support = W ∧ ¬ validModStep m n (p.config 1) (p.config (Multiplicative.ofAdd (1 : ℤ)))}

private lemma modCounterShift_isOfFiniteType (m n : ℕ) [NeZero m] [NeZero n]
    [TopologicalSpace (ZMod m × Fin n)] [DiscreteTopology (ZMod m × Fin n)] :
    (modCounterShift m n).IsOfFiniteType := by
  let W : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd (1 : ℤ)}
  let F : Set (Pattern (ZMod m × Fin n) (Multiplicative ℤ)) :=
    {p | p.support = W ∧ ¬ validModStep m n (p.config 1) (p.config (Multiplicative.ofAdd (1 : ℤ)))}
  exact (MulSubshift.hasWindow_iff.mpr
    ⟨F, fun _ hp ↦ hp.1.subset, rfl⟩ : (modCounterShift m n).HasWindow W).isOfFiniteType

private lemma mem_modCounterShift_iff {m n : ℕ} [NeZero n]
    [TopologicalSpace (ZMod m × Fin n)] [DiscreteTopology (ZMod m × Fin n)]
    {x : Multiplicative ℤ → ZMod m × Fin n} :
    x ∈ modCounterShift m n ↔
      ∀ z : ℤ, validModStep m n (x (Multiplicative.ofAdd z))
        (x (Multiplicative.ofAdd (z + 1))) := by
  let W : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd (1 : ℤ)}
  have h1W : (1 : Multiplicative ℤ) ∈ W := by simp [W]
  have h2W : Multiplicative.ofAdd (1 : ℤ) ∈ W := by simp [W]
  rw [modCounterShift, MulSubshift.mem_ofForbidden_iff]
  refine ⟨fun hx z ↦ ?_, fun hx p ⟨hpsupp, hpbad⟩ g hoc ↦ ?_⟩
  · by_contra hbad
    let g : Multiplicative ℤ := Multiplicative.ofAdd z
    let p : Pattern (ZMod m × Fin n) (Multiplicative ℤ) := Pattern.fromConfig (mulShift g x) W
    refine hx p ⟨Pattern.fromConfig_support _ W, ?_⟩ g (Pattern.mulOccursInAt_iff.mpr fun u hu ↦
      (Pattern.fromConfig_config_of_mem (mulShift g x) W
        (Pattern.fromConfig_support (mulShift g x) W ▸ hu)).symm)
    rw [Pattern.fromConfig_config_of_mem _ W h1W, Pattern.fromConfig_config_of_mem _ W h2W]
    simpa only [mulShift_apply, mul_one, g, ← ofAdd_add] using hbad
  · rw [Pattern.mulOccursInAt_iff, hpsupp] at hoc
    have hc1 := hoc 1 h1W; have hc2 := hoc (Multiplicative.ofAdd (1 : ℤ)) h2W
    rw [mul_one, ← ofAdd_toAdd g] at hc1; rw [← ofAdd_toAdd g, ← ofAdd_add] at hc2
    rw [← hc1, ← hc2] at hpbad; exact hpbad (hx g.toAdd)

private def mkModCounterConfig {m n : ℕ} (r : Fin m) (s : ℤ → Fin n)
    (g : Multiplicative ℤ) : ZMod m × Fin n :=
  (((g.toAdd + r.1 : ℤ) : ZMod m), s ((g.toAdd + r.1) / (m : ℤ)))

private lemma mkModCounterConfig_mem {m n : ℕ} [NeZero n]
    [TopologicalSpace (ZMod m × Fin n)] [DiscreteTopology (ZMod m × Fin n)]
    (hm : 0 < m) (r : Fin m) (s : ℤ → Fin n) :
    mkModCounterConfig r s ∈ modCounterShift m n := by
  rw [mem_modCounterShift_iff]; intro z
  have hm_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  let a : ℤ := z + r.1
  have hz1 : z + 1 + (r.1 : ℤ) = a + 1 := by ring
  refine ⟨by simp [mkModCounterConfig, toAdd_ofAdd, hz1, a, Int.cast_add], fun hne0 ↦ ?_⟩
  simp only [mkModCounterConfig, toAdd_ofAdd, hz1] at hne0 ⊢
  have hrem_nn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm_int.ne'
  have hrem_lt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a hm_int
  have hrem_ne : a % (m : ℤ) + 1 ≠ (m : ℤ) := fun heq ↦ hne0 <|
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 1) m).mpr
      ⟨a / (m : ℤ) + 1, by linarith [Int.mul_ediv_add_emod a (m : ℤ)]⟩
  have hdecomp : a + 1 = (a % (m : ℤ) + 1) + (m : ℤ) * (a / (m : ℤ)) := by
    linarith [Int.mul_ediv_add_emod a (m : ℤ)]
  refine congrArg s ?_
  rw [hdecomp, Int.add_mul_ediv_left _ _ hm_int.ne',
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private lemma eq_mkModCounterConfig_of_mem {m n : ℕ} [NeZero m] [NeZero n]
    [TopologicalSpace (ZMod m × Fin n)] [DiscreteTopology (ZMod m × Fin n)] (hm : 0 < m)
    {x : Multiplicative ℤ → ZMod m × Fin n} (hx : x ∈ modCounterShift m n) :
    ∃ (r : Fin m) (s : ℤ → Fin n), x = mkModCounterConfig r s := by
  have hstep := mem_modCounterShift_iff.mp hx
  let r : Fin m := ⟨(x 1).1.val, (x 1).1.val_lt⟩
  have hfst : ∀ z : ℤ, (x (Multiplicative.ofAdd z)).1 = ((z + r.1 : ℤ) : ZMod m) := fun z ↦ by
    induction z using Int.induction_on with
    | zero => simp [r]
    | succ k ih => rw [(hstep k).1, ih]; push_cast; ring
    | pred k ih =>
      have hk := (hstep (-(k : ℤ) - 1)).1; rw [sub_add_cancel] at hk
      rw [eq_sub_of_add_eq hk.symm, ih]; push_cast; ring
  let s : ℤ → Fin n := fun q ↦ (x (Multiplicative.ofAdd (q * (m : ℤ) - r.1))).2
  have hsnd_step : ∀ (q : ℤ) (k : ℕ), k < m →
      (x (Multiplicative.ofAdd (q * (m : ℤ) - r.1 + (k : ℤ)))).2 = s q := by
    intro q k; induction k with
    | zero => intro _; simp [s]
    | succ k ih =>
      intro hk_lt
      let z' : ℤ := q * (m : ℤ) - r.1 + (k : ℤ)
      have hz'1 : q * (m : ℤ) - r.1 + ((k + 1 : ℕ) : ℤ) = z' + 1 := by push_cast; ring
      rw [hz'1, (hstep z').2, ih (Nat.lt_of_succ_lt hk_lt)]; rw [hfst (z' + 1)]
      have halg : z' + 1 + (r.1 : ℤ) = q * (m : ℤ) + ((k + 1 : ℕ) : ℤ) := by
        dsimp only [z']; push_cast; ring
      rw [halg, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_self, mul_zero, zero_add]
      intro hzero
      have hval := congrArg ZMod.val hzero
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hk_lt] at hval; omega
  refine ⟨r, s, funext fun g ↦ Prod.ext
    (by simpa only [mkModCounterConfig, ofAdd_toAdd] using hfst g.toAdd) ?_⟩
  simp only [mkModCounterConfig]
  have hm_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  let q : ℤ := (g.toAdd + r.1) / (m : ℤ)
  let rem : ℕ := ((g.toAdd + r.1) % (m : ℤ)).toNat
  have hrem_nn : 0 ≤ (g.toAdd + r.1) % (m : ℤ) := Int.emod_nonneg _ hm_int.ne'
  have hrem_lt : (g.toAdd + r.1) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hm_int
  have hg_eq : g.toAdd = q * (m : ℤ) - r.1 + (rem : ℤ) := by
    have hdiv : (m : ℤ) * q + (rem : ℤ) = g.toAdd + r.1 := by
      rw [Int.toNat_of_nonneg hrem_nn]; exact Int.mul_ediv_add_emod (g.toAdd + r.1) (m : ℤ)
    linarith
  conv_lhs => rw [← ofAdd_toAdd g, hg_eq]
  exact hsnd_step q rem (by omega)

private lemma natCard_admissibleBlocks_modCounterShift_bounds {m n : ℕ} [NeZero m] [NeZero n]
    [TopologicalSpace (ZMod m × Fin n)] [DiscreteTopology (ZMod m × Fin n)]
    (hm : 0 < m) (hn : 0 < n) (L : ℕ) :
    let XS : Set (Multiplicative ℤ → ZMod m × Fin n) := modCounterShift m n
    n ^ (L + 1) ≤ Nat.card (admissibleBlocks XS (mulIntInterval ((L + 1) * m - 1))) ∧
    Nat.card (admissibleBlocks XS (mulIntInterval ((L + 1) * m - 1))) ≤ m * n ^ (L + 2) := by
  intro XS
  let B := admissibleBlocks XS (mulIntInterval ((L + 1) * m - 1))
  let instFinB : Fintype B := Fintype.ofFinite B
  have hm_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hpos_prod : 1 ≤ (L + 1) * m := Nat.mul_pos (Nat.succ_pos L) hm
  refine ⟨?_, ?_⟩
  · let emb : (Fin (L + 1) → Fin n) → B := fun t ↦
      let s : ℤ → Fin n := fun q ↦
        if hq : 0 ≤ q ∧ q < (L + 1 : ℤ) then t ⟨q.toNat, by omega⟩ else ⟨0, hn⟩
      ⟨fun u ↦ mkModCounterConfig ⟨0, hm⟩ s u.1,
        mem_admissibleBlocks_iff.mpr ⟨_, mkModCounterConfig_mem hm ⟨0, hm⟩ s, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun t₁ t₂ ht ↦ funext fun j ↦ by
      have hj_mem : Multiplicative.ofAdd (((j.1 * m : ℕ) : ℤ)) ∈
          mulIntInterval ((L + 1) * m - 1) := by
        rw [mem_mulIntInterval_iff, toAdd_ofAdd]
        have := Nat.mul_lt_mul_of_pos_right j.2 hm
        exact ⟨Int.natCast_nonneg _, by omega⟩
      have hval := congrArg (fun b : B ↦ (b.1 ⟨_, hj_mem⟩).2) ht
      dsimp only [emb, mkModCounterConfig] at hval
      simp only [toAdd_ofAdd, Nat.cast_zero, add_zero, Nat.cast_mul,
        Int.mul_ediv_cancel _ hm_int.ne'] at hval
      have hj_cond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (L + 1 : ℤ) :=
        ⟨Int.natCast_nonneg _, by exact_mod_cast j.2⟩
      rw [dite_eq_left hj_cond, dite_eq_left hj_cond] at hval
      simpa only [Int.toNat_natCast] using hval
    calc n ^ (L + 1) = Fintype.card (Fin (L + 1) → Fin n) := by simp
      _ ≤ Fintype.card B := Fintype.card_le_of_injective emb hemb_inj
      _ = Nat.card B := Nat.card_eq_fintype_card.symm
  · let surjMap : Fin m × (Fin (L + 2) → Fin n) → B := fun ⟨r, u⟩ ↦
      let s : ℤ → Fin n := fun q ↦
        if hq : 0 ≤ q ∧ q < (L + 2 : ℤ) then u ⟨q.toNat, by omega⟩ else ⟨0, hn⟩
      ⟨fun v ↦ mkModCounterConfig r s v.1,
        mem_admissibleBlocks_iff.mpr ⟨_, mkModCounterConfig_mem hm r s, rfl⟩⟩
    have hsurj : Function.Surjective surjMap := fun ⟨w, hw⟩ ↦ by
      rcases mem_admissibleBlocks_iff.mp hw with ⟨x, hx, rfl⟩
      obtain ⟨r, s, rfl⟩ := eq_mkModCounterConfig_of_mem hm hx
      refine ⟨(r, fun j ↦ s j.1), Subtype.ext <| funext fun v ↦ ?_⟩
      dsimp only [surjMap, mkModCounterConfig]; congr 1
      have hv := mem_mulIntInterval_iff.mp v.2
      have hv_lt : v.1.toAdd + r.1 < ((L + 2 : ℕ) : ℤ) * (m : ℤ) := by
        have hr_lt : (r.1 : ℤ) < (m : ℤ) := by exact_mod_cast r.2
        have hv_max : v.1.toAdd < (((L + 1) * m : ℕ) : ℤ) := by omega
        push_cast at hv_max ⊢; linarith
      have hq_nn : 0 ≤ (v.1.toAdd + r.1) / (m : ℤ) :=
        Int.ediv_nonneg (by have := hv.1; omega) hm_int.le
      rw [dite_eq_left ⟨hq_nn, Int.ediv_lt_of_lt_mul hm_int hv_lt⟩]
      exact congrArg s (Int.toNat_of_nonneg hq_nn)
    calc Nat.card B = Fintype.card B := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Fin m × (Fin (L + 2) → Fin n)) := Fintype.card_le_of_surjective _ hsurj
      _ = m * n ^ (L + 2) := by simp

/-- Every element of `ratLogSet` is attained as the topological entropy of a nonempty subshift of
finite type on `Multiplicative ℤ`. -/
theorem ratLogSet_subset_sftEntropySet_multiplicative_int :
    ratLogSet ⊆ sftEntropySet (Multiplicative ℤ) := by
  intro r hr
  rcases mem_ratLogSet_iff.mp hr with ⟨n, m, hn, hm, rfl⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let instTopProd : TopologicalSpace (ZMod m × Fin n) := ⊥
  have : DiscreteTopology (ZMod m × Fin n) := ⟨rfl⟩
  let X : MulSubshift (ZMod m × Fin n) (Multiplicative ℤ) := modCounterShift m n
  let instInhProd : Inhabited (ZMod m × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  refine mem_sftEntropySet_iff.mpr ⟨ZMod m × Fin n, instTopProd, ⟨rfl⟩, inferInstance, instInhProd,
    X, modCounterShift_isOfFiniteType m n,
    ⟨mkModCounterConfig ⟨0, hm⟩ (fun _ ↦ ⟨0, hn⟩), mkModCounterConfig_mem hm _ _⟩, ?_⟩
  refine topEntropy_eq_of_interval_bounds X hm (Nat.cast_pos.mpr hn)
    (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)) fun L ↦ ?_
  obtain ⟨hl, hu⟩ := natCard_admissibleBlocks_modCounterShift_bounds hm hn L
  exact ⟨by exact_mod_cast hl, (Nat.cast_le.mpr hu).trans_eq (by push_cast; ring)⟩

/-- **Strict inclusion** $\mathcal{E}(\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z})
\subsetneq \mathcal{E}(\mathbb{Z})$: every SFT entropy on `Multiplicative (ℕ →₀ ZMod 2)` is an SFT
entropy on `Multiplicative ℤ`, while `Real.log Real.goldenRatio` lies in
`sftEntropySet (Multiplicative ℤ)` but not in `sftEntropySet (Multiplicative (ℕ →₀ ZMod 2))`. -/
theorem sftEntropySet_multiplicative_finsupp_zmod_two_ssubset :
    sftEntropySet (Multiplicative (ℕ →₀ ZMod 2)) ⊂ sftEntropySet (Multiplicative ℤ) := by
  have : TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) :=
    isLocallyFinite_multiplicative_finsupp_zmod_two
  refine Set.ssubset_iff_subset_ne.mpr ⟨(sftEntropySet_subset_ratLogSet_of_isLocallyFinite _).trans
    ratLogSet_subset_sftEntropySet_multiplicative_int, fun heq ↦ ?_⟩
  have hmem : Real.log Real.goldenRatio ∈ sftEntropySet (Multiplicative (ℕ →₀ ZMod 2)) := by
    rw [heq]; exact log_goldenRatio_mem_sftEntropySet_multiplicative_int
  exact log_goldenRatio_notMem_ratLogSet
    (sftEntropySet_subset_ratLogSet_of_isLocallyFinite _ hmem)

end ModCounterAndStrictInclusion

end Papers.arxiv_2304_07582
