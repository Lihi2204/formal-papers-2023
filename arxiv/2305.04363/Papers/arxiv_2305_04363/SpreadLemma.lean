module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2305_04363.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harris–FKG Inequality and the Spread Lemma

Proves Theorem 2.1 (`thm:FKG`, Harris–FKG inequality) and the Spread Lemma via multi-round
Bernoulli peeling under standard Lean axioms, providing the probabilistic foundation for the
Improved Robust Sunflower Lemma in `Papers.arxiv_2305_04363.RobustSunflower`.

## Main results

* `Papers.arxiv_2305_04363.harris_fkg_productBoolPMF`: Theorem 2.1 (`thm:FKG`,
  `random.tex:472`), derived from Mathlib's `fkg`.
* `Papers.arxiv_2305_04363.harris_fkg_bernoulliSubsetPMF`: Harris–FKG for `bernoulliSubsetPMF`.
* `Papers.arxiv_2305_04363.bernoulliSubsetPMF_superset`: exact probability that a `q`-random
  subset contains a given set `S`.
* `Papers.arxiv_2305_04363.bernoulliSubsetPMF_mono_of_isUpperSet`: monotonicity of
  `bernoulliSubsetPMF` for upward-closed events.
* `Papers.arxiv_2305_04363.IsSpread`, `Papers.arxiv_2305_04363.spread_miss_prob_le`: the
  Spread Lemma for `r`-spread distributions on finite subsets.
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Finset
open scoped unitInterval ENNReal

/-! ### Theorem 2.1: Harris–FKG Inequality -/

/-- **Theorem 2.1 (`thm:FKG`, `random.tex:472`)**: Harris–FKG inequality for any product
distribution over `ι → Bool` and any two monotone (upward-closed) events `A, B`. -/
theorem harris_fkg_productBoolPMF {ι : Type*} [Fintype ι] (p : ι → I)
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ((productBoolPMF p).toOuterMeasure A).toReal *
        ((productBoolPMF p).toOuterMeasure B).toReal ≤
      ((productBoolPMF p).toOuterMeasure (A ∩ B)).toReal := by
  classical
  let μ : (ι → Bool) → ℝ := fun x => (productBoolPMF p x).toReal
  let f : (ι → Bool) → ℝ := fun x => if x ∈ A then 1 else 0
  let g : (ι → Bool) → ℝ := fun x => if x ∈ B then 1 else 0
  have hμ₀ : 0 ≤ μ := fun _ => ENNReal.toReal_nonneg
  have hf₀ : 0 ≤ f := fun x => by dsimp [f]; split_ifs <;> norm_num
  have hg₀ : 0 ≤ g := fun x => by dsimp [g]; split_ifs <;> norm_num
  have hf : Monotone f := fun x y hxy => by
    dsimp [f]
    split_ifs with hx hy
    · exact le_rfl
    · exact absurd (hA hxy hx) hy
    · exact zero_le_one
    · exact le_rfl
  have hg : Monotone g := fun x y hxy => by
    dsimp [g]
    split_ifs with hx hy
    · exact le_rfl
    · exact absurd (hB hxy hx) hy
    · exact zero_le_one
    · exact le_rfl
  have hlog : ∀ a b : ι → Bool, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b) := by
    intro a b
    dsimp [μ]
    simp only [productBoolPMF_apply_toReal, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    change (if a i then (p i : ℝ) else 1 - p i) * (if b i then (p i : ℝ) else 1 - p i) =
      (if a i && b i then (p i : ℝ) else 1 - p i) *
        (if a i || b i then (p i : ℝ) else 1 - p i)
    cases a i <;> cases b i <;> simp [mul_comm]
  have hfkg := fkg f g μ hμ₀ hf₀ hg₀ hf hg hlog
  have hsum1 : ∑ a, μ a = 1 := sum_toReal (productBoolPMF p)
  have hAeq : ∑ a, μ a * f a = ((productBoolPMF p).toOuterMeasure A).toReal :=
    (toOuterMeasure_toReal_eq_sum_ite (productBoolPMF p) A).symm
  have hBeq : ∑ a, μ a * g a = ((productBoolPMF p).toOuterMeasure B).toReal :=
    (toOuterMeasure_toReal_eq_sum_ite (productBoolPMF p) B).symm
  have hABeq : ∑ a, μ a * (f a * g a) = ((productBoolPMF p).toOuterMeasure (A ∩ B)).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [f, g]
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [ha, hb, μ]
  rw [hsum1, one_mul, hAeq, hBeq, hABeq] at hfkg
  exact hfkg

/-- Harris–FKG inequality for `bernoulliSubsetPMF ι p` and two upward-closed families of subsets
of `ι`. -/
theorem harris_fkg_bernoulliSubsetPMF {ι : Type*} [Fintype ι] (p : I)
    {A B : Set (Finset ι)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ((bernoulliSubsetPMF ι p).toOuterMeasure A).toReal *
        ((bernoulliSubsetPMF ι p).toOuterMeasure B).toReal ≤
      ((bernoulliSubsetPMF ι p).toOuterMeasure (A ∩ B)).toReal := by
  let toSet : (ι → Bool) → Finset ι := fun x => Finset.univ.filter fun i => x i = true
  have hmono : Monotone toSet := fun x y hxy i hi => by
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_antisymm (Bool.le_true _) (hi ▸ hxy i)
  have hA' : IsUpperSet (toSet ⁻¹' A) := fun x y hxy hx => hA (hmono hxy) hx
  have hB' : IsUpperSet (toSet ⁻¹' B) := fun x y hxy hx => hB (hmono hxy) hx
  rw [bernoulliSubsetPMF_toOuterMeasure, bernoulliSubsetPMF_toOuterMeasure,
    bernoulliSubsetPMF_toOuterMeasure, Set.preimage_inter, bernoulliBoolPMF_eq_product]
  exact harris_fkg_productBoolPMF (fun _ => p) hA' hB'

/-! ### Elementary Identities for `bernoulliSubsetPMF` -/

/-- Binomial expansion indexed by the powerset of a finite set `S`. -/
theorem sum_powerset_pow_mul_pow {ι : Type*} (S : Finset ι) (a b : ℝ) :
    ∑ A ∈ S.powerset, a ^ A.card * b ^ (S.card - A.card) = (a + b) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.card_insert_of_notMem hx]
      have h1 : ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card + 1 - A.card) =
          b * ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card - A.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.1 hA)
        rw [show s.card + 1 - A.card = (s.card - A.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ A ∈ s.powerset.image (insert x),
          a ^ A.card * b ^ (s.card + 1 - A.card) =
          a * ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card - A.card) := by
        rw [Finset.sum_image (fun A hA B hB hab => by
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.1 hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.1 hB h)
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using
            congrArg (Finset.erase · x) hab)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.1 hA h)
        rw [Finset.card_insert_of_notMem hxA, Nat.add_sub_add_right, pow_succ]
        ring
      rw [h1, h2, ih, pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA'
      exact hx (Finset.mem_powerset.1 hA (Finset.mem_insert_self x B))

private theorem bernoulliSubsetPMF_pos {ι : Type*} [Fintype ι] {q : I}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (R : Finset ι) :
    0 < (bernoulliSubsetPMF ι q R).toReal := by
  rw [bernoulliSubsetPMF_apply_toReal]
  have h1 : 0 < 1 - (q : ℝ) := sub_pos.2 hq1
  positivity

private theorem finset_sdiff_subset_iff {ι : Type*} [DecidableEq ι] {a b c : Finset ι} :
    a \ b ⊆ c ↔ a ⊆ c ∪ b := by
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro h x hx
    by_cases hxb : x ∈ b
    · exact Or.inr hxb
    · exact Or.inl (h ⟨hx, hxb⟩)
  · intro h x hx
    exact (h hx.1).resolve_right hx.2

private theorem bernoulliSubsetPMF_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : I) {R z : Finset ι} (hRz : R ⊆ z) :
    (∑ W ∈ Finset.univ.filter (fun W : Finset ι => W ∪ R = z),
        (bernoulliSubsetPMF ι q W).toReal) * (q : ℝ) ^ R.card =
      (bernoulliSubsetPMF ι q z).toReal := by
  have hleft : ∀ W ∈ Finset.univ.filter (fun W : Finset ι => W ∪ R = z),
      (z \ R) ∪ (W ∩ R) = W := by
    intro W hW
    have hWR : W ∪ R = z := (Finset.mem_filter.1 hW).2
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    rw [← hWR, Finset.mem_union]
    tauto
  have hbij :
      ∑ W ∈ Finset.univ.filter (fun W : Finset ι => W ∪ R = z),
        (bernoulliSubsetPMF ι q W).toReal =
      ∑ A ∈ R.powerset, (bernoulliSubsetPMF ι q ((z \ R) ∪ A)).toReal := by
    refine Finset.sum_nbij' (fun W => W ∩ R) (fun A => (z \ R) ∪ A) ?_ ?_ hleft ?_ ?_
    · intro W _
      exact Finset.mem_powerset.2 Finset.inter_subset_right
    · intro A hA
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.union_assoc, Finset.union_eq_right.2 (Finset.mem_powerset.1 hA),
        Finset.sdiff_union_of_subset hRz]
    · intro A hA
      have hAR : A ⊆ R := Finset.mem_powerset.1 hA
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro h
        rcases h.1 with ⟨_, hnr⟩ | hx
        · exact absurd h.2 hnr
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hAR hx⟩
    · intro W hW
      rw [hleft W hW]
  rw [hbij, Finset.sum_mul, bernoulliSubsetPMF_apply_toReal]
  have hterm : ∀ A ∈ R.powerset,
      (bernoulliSubsetPMF ι q ((z \ R) ∪ A)).toReal * (q : ℝ) ^ R.card =
        ((q : ℝ) ^ z.card * (1 - (q : ℝ)) ^ (Fintype.card ι - z.card)) *
          ((q : ℝ) ^ A.card * (1 - (q : ℝ)) ^ (R.card - A.card)) := by
    intro A hA
    have hAR : A ⊆ R := Finset.mem_powerset.1 hA
    have hdisj : Disjoint (z \ R) A := Finset.sdiff_disjoint.mono_right hAR
    have hcard : ((z \ R) ∪ A).card = z.card - R.card + A.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hRz]
    have hRz_card : R.card ≤ z.card := Finset.card_le_card hRz
    have hAR_card : A.card ≤ R.card := Finset.card_le_card hAR
    have hz_card : z.card ≤ Fintype.card ι := Finset.card_le_univ z
    rw [bernoulliSubsetPMF_apply_toReal, hcard]
    have hq_exp : z.card - R.card + A.card + R.card = z.card + A.card := by omega
    have h1q_exp : Fintype.card ι - (z.card - R.card + A.card) =
        (Fintype.card ι - z.card) + (R.card - A.card) := by omega
    calc (q : ℝ) ^ (z.card - R.card + A.card) *
            (1 - (q : ℝ)) ^ (Fintype.card ι - (z.card - R.card + A.card)) * (q : ℝ) ^ R.card
        = ((q : ℝ) ^ (z.card - R.card + A.card) * (q : ℝ) ^ R.card) *
            (1 - (q : ℝ)) ^ ((Fintype.card ι - z.card) + (R.card - A.card)) := by
            rw [h1q_exp]; ring
      _ = (q : ℝ) ^ (z.card + A.card) *
            ((1 - (q : ℝ)) ^ (Fintype.card ι - z.card) * (1 - (q : ℝ)) ^ (R.card - A.card)) := by
            rw [← pow_add, hq_exp, pow_add (1 - (q : ℝ))]
      _ = _ := by rw [pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_pow_mul_pow]
  simp

/-- Exact probability that a `q`-random subset of `ι` contains a fixed set `S`. -/
theorem bernoulliSubsetPMF_superset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : I) (S : Finset ι) :
    ∑ W ∈ Finset.univ.filter (fun W : Finset ι => S ⊆ W),
        (bernoulliSubsetPMF ι q W).toReal = (q : ℝ) ^ S.card := by
  have hbij :
      ∑ W ∈ Finset.univ.filter (fun W : Finset ι => S ⊆ W),
        (bernoulliSubsetPMF ι q W).toReal =
      ∑ A ∈ Sᶜ.powerset, (bernoulliSubsetPMF ι q (S ∪ A)).toReal := by
    refine Finset.sum_nbij' (fun W => W \ S) (fun A => S ∪ A) ?_ ?_ ?_ ?_ ?_
    · intro W _
      rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right]
      exact Finset.sdiff_disjoint
    · intro A _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro W hW
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hW).2
    · intro A hA
      have hdisj : Disjoint S A :=
        Finset.subset_compl_iff_disjoint_left.1 (Finset.mem_powerset.1 hA)
      rw [Finset.union_sdiff_cancel_left hdisj]
    · intro W hW
      rw [Finset.union_sdiff_of_subset (Finset.mem_filter.1 hW).2]
  rw [hbij]
  have hterm : ∀ A ∈ Sᶜ.powerset,
      (bernoulliSubsetPMF ι q (S ∪ A)).toReal =
        (q : ℝ) ^ S.card * ((q : ℝ) ^ A.card * (1 - (q : ℝ)) ^ (Sᶜ.card - A.card)) := by
    intro A hA
    have hdisj : Disjoint S A :=
      Finset.subset_compl_iff_disjoint_left.1 (Finset.mem_powerset.1 hA)
    have hcard : (S ∪ A).card = S.card + A.card := Finset.card_union_of_disjoint hdisj
    have hcompl : Fintype.card ι - (S.card + A.card) = Sᶜ.card - A.card := by
      rw [Finset.card_compl]; omega
    rw [bernoulliSubsetPMF_apply_toReal, hcard, hcompl, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_pow_mul_pow]
  simp

private def unionProb (q₁ q₂ : I) : I :=
  ⟨1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)),
    by
      have h1 : (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) ≤ 1 * 1 :=
        mul_le_mul (by linarith [q₁.2.1]) (by linarith [q₂.2.1])
          (sub_nonneg.2 q₂.2.2) zero_le_one
      linarith,
    by
      have h1 : 0 ≤ (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) :=
        mul_nonneg (sub_nonneg.2 q₁.2.2) (sub_nonneg.2 q₂.2.2)
      linarith⟩

private theorem unionProb_val (q₁ q₂ : I) :
    (unionProb q₁ q₂ : ℝ) = 1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) :=
  rfl

private theorem bernoulliSubsetPMF_union_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₁ q₂ : I) :
    ((bernoulliSubsetPMF ι q₁).bind fun W₁ =>
        (bernoulliSubsetPMF ι q₂).map fun W₂ => W₁ ∪ W₂) =
      bernoulliSubsetPMF ι (unionProb q₁ q₂) := by
  let toSet : (ι → Bool) → Finset ι := fun x => Finset.univ.filter fun i => x i = true
  have h1 : ((bernoulliSubsetPMF ι q₁).bind fun W₁ =>
      (bernoulliSubsetPMF ι q₂).map fun W₂ => W₁ ∪ W₂) =
      ((bernoulliBoolPMF ι q₁).bind fun x₁ =>
        (bernoulliBoolPMF ι q₂).map fun x₂ => fun i => x₁ i || x₂ i).map toSet := by
    rw [bernoulliSubsetPMF_eq_map, bernoulliSubsetPMF_eq_map, PMF.bind_map, PMF.map_bind]
    congr 1 with x₁ : 1
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1 with x₂ : 1
    ext i
    simp [toSet]
  rw [h1, bernoulliSubsetPMF_eq_map]
  congr 1
  have hcoord : ∀ (b₁ : Bool), (coin q₂).map (fun b₂ => b₁ || b₂) =
      if b₁ then PMF.pure true else coin q₂ := by
    intro b₁
    cases b₁
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact PMF.map_id (coin q₂)
    · simp only [Bool.true_or, ↓reduceIte]
      ext b
      rw [PMF.map_apply]
      by_cases hb : b = true
      · subst hb
        simp only [↓reduceIte, PMF.pure_apply_self]
        exact (coin q₂).tsum_coe
      · have hbf : b = false := Bool.eq_false_iff.2 hb
        subst hbf; simp [PMF.pure_apply]
  have hbool : (coin q₁).bind (fun b₁ => (coin q₂).map fun b₂ => b₁ || b₂) =
      coin (unionProb q₁ q₂) := by
    ext b
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hsub : 1 - (unionProb q₁ q₂ : ℝ) = (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) := by
      rw [unionProb_val]; ring
    cases b
    · simp only [hcoord, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply,
        mul_zero, zero_add, coin_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.2 q₁.2.2), hsub]
    · simp only [hcoord, ↓reduceIte, PMF.pure_apply_self, mul_one, Bool.false_eq_true,
        coin_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.2 q₁.2.2),
        ← ENNReal.ofReal_add q₁.2.1 (mul_nonneg (sub_nonneg.2 q₁.2.2) q₂.2.1)]
      congr 1
      rw [unionProb_val]
      ring
  have hpi :
      ((bernoulliBoolPMF ι q₁).bind fun x₁ =>
        (bernoulliBoolPMF ι q₂).map fun x₂ => fun i => x₁ i || x₂ i) =
      Cslib.Probability.PMF.pi (fun _ : ι =>
        (coin q₁).bind fun b₁ => (coin q₂).map fun b₂ => b₁ || b₂) := by
    rw [bernoulliBoolPMF_eq_product, bernoulliBoolPMF_eq_product,
      productBoolPMF_eq_pi, productBoolPMF_eq_pi, pi_bind]
    congr 1 with x₁ : 1
    rw [pi_map]
  rw [hpi]
  simp only [hbool, bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]

/-- Monotonicity of `bernoulliSubsetPMF` for upward-closed events. -/
theorem bernoulliSubsetPMF_mono_of_isUpperSet {ι : Type*} [Fintype ι]
    {p₁ p₂ : I} (hp : (p₁ : ℝ) ≤ (p₂ : ℝ)) {E : Set (Finset ι)} (hE : IsUpperSet E) :
    ((bernoulliSubsetPMF ι p₁).toOuterMeasure E).toReal ≤
      ((bernoulliSubsetPMF ι p₂).toOuterMeasure E).toReal := by
  classical
  by_cases h1 : (p₁ : ℝ) = 1
  · have hp2 : p₁ = p₂ := Subtype.ext (le_antisymm hp (h1 ▸ p₂.2.2))
    rw [hp2]
  · have hpos : 0 < 1 - (p₁ : ℝ) := sub_pos.2 (lt_of_le_of_ne p₁.2.2 h1)
    let s : I := ⟨((p₂ : ℝ) - (p₁ : ℝ)) / (1 - (p₁ : ℝ)),
      div_nonneg (sub_nonneg.2 hp) hpos.le,
      (div_le_one hpos).2 (by linarith [p₂.2.2])⟩
    have hu : unionProb p₁ s = p₂ := by
      apply Subtype.ext
      rw [unionProb_val]
      change 1 - (1 - (p₁ : ℝ)) * (1 - ((p₂ : ℝ) - (p₁ : ℝ)) / (1 - (p₁ : ℝ))) = (p₂ : ℝ)
      field_simp [hpos.ne']
      ring
    rw [← hu, ← bernoulliSubsetPMF_union_indep p₁ s]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_bind_apply]
    calc (bernoulliSubsetPMF ι p₁).toOuterMeasure E
        = ∑' W₁, bernoulliSubsetPMF ι p₁ W₁ * E.indicator 1 W₁ :=
            toOuterMeasure_eq_tsum_mul_indicator _ _
      _ ≤ ∑' W₁, bernoulliSubsetPMF ι p₁ W₁ *
            ((bernoulliSubsetPMF ι s).map fun W₂ => W₁ ∪ W₂).toOuterMeasure E := by
          refine tsum_le_tsum fun W₁ => mul_le_mul_right ?_ _
          by_cases hW : W₁ ∈ E
          · rw [Set.indicator_of_mem hW, Pi.one_apply, PMF.toOuterMeasure_map_apply]
            have huniv : ((fun W₂ => W₁ ∪ W₂) ⁻¹' E) = Set.univ :=
              Set.eq_univ_iff_forall.2 fun W₂ => hE Finset.subset_union_left hW
            rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
          · simp [Set.indicator_of_notMem hW]

/-! ### Spread Distributions and the Spread Lemma -/

/-- A probability distribution `μ` on subsets of `ι` is `r`-spread if for every subset `T`,
`Pr_{S ~ μ}[T ⊆ S] ≤ r⁻¹ ^ |T|`. -/
def IsSpread {ι : Type*} (r : ℝ) (μ : PMF (Finset ι)) : Prop :=
  ∀ T : Finset ι, (μ.toOuterMeasure {S | T ⊆ S}).toReal ≤ r⁻¹ ^ T.card

/-- Characterization of `IsSpread`. -/
theorem isSpread_iff {ι : Type*} {r : ℝ} {μ : PMF (Finset ι)} :
    IsSpread r μ ↔ ∀ T : Finset ι, (μ.toOuterMeasure {S | T ⊆ S}).toReal ≤ r⁻¹ ^ T.card :=
  Iff.rfl

private theorem spread_one_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) {q : I} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hrq : 1 ≤ r * (q : ℝ)) {μ : PMF (Finset ι)} (hμ : IsSpread r μ) :
    ∃ chooseMin : Finset ι → Finset ι,
      (∀ z : Finset ι, (∃ R ∈ μ.support, R ⊆ z) →
        chooseMin z ∈ μ.support ∧ chooseMin z ⊆ z ∧
          ∀ R ∈ μ.support, R ⊆ z → (chooseMin z).card ≤ R.card) ∧
      (∑ W : Finset ι, ∑ R : Finset ι,
          (bernoulliSubsetPMF ι q W).toReal * (μ R).toReal *
            ((R ∩ chooseMin (W ∪ R)).card : ℝ)) * Real.log (r * (q : ℝ)) ≤
        (∑ R : Finset ι, (μ R).toReal * (R.card : ℝ)) * Real.log 6 := by
  classical
  have hex : ∀ z : Finset ι, (∃ R ∈ μ.support, R ⊆ z) →
      ∃ S ∈ μ.support, S ⊆ z ∧ ∀ R ∈ μ.support, R ⊆ z → S.card ≤ R.card := by
    intro z hz
    let cand : Finset (Finset ι) := Finset.univ.filter fun R => R ∈ μ.support ∧ R ⊆ z
    have hne : cand.Nonempty := by
      obtain ⟨R, hR, hRz⟩ := hz
      exact ⟨R, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR, hRz⟩⟩
    obtain ⟨S, hS, hmin⟩ := cand.exists_min_image Finset.card hne
    have hS' := Finset.mem_filter.1 hS
    exact ⟨S, hS'.2.1, hS'.2.2, fun R hR hRz =>
      hmin R (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR, hRz⟩)⟩
  let chooseMin : Finset ι → Finset ι := fun z =>
    if h : ∃ R ∈ μ.support, R ⊆ z then (hex z h).choose else ∅
  have hchoose : ∀ z, (∃ R ∈ μ.support, R ⊆ z) →
      chooseMin z ∈ μ.support ∧ chooseMin z ⊆ z ∧
        ∀ R ∈ μ.support, R ⊆ z → (chooseMin z).card ≤ R.card := by
    intro z hz
    simp only [chooseMin, dite_eq_left hz]
    exact (hex z hz).choose_spec
  refine ⟨chooseMin, hchoose, ?_⟩
  let μq : Finset ι → ℝ := fun W => (bernoulliSubsetPMF ι q W).toReal
  have hμq_pos : ∀ W, 0 < μq W := bernoulliSubsetPMF_pos hq0 hq1
  have hμq_sum : ∑ W : Finset ι, μq W = 1 := sum_toReal (bernoulliSubsetPMF ι q)
  have hμ_sum : ∑ R : Finset ι, (μ R).toReal = 1 := sum_toReal μ
  let M : Finset ι → Finset ι → ℝ := fun t z =>
    ∑ R ∈ Finset.univ.filter (fun R : Finset ι => t ⊆ R ∧ R ⊆ z),
      (μ R).toReal * ((q : ℝ)⁻¹ ^ R.card)
  let Tfun : Finset ι → Finset ι → Finset ι := fun W R => R ∩ chooseMin (W ∪ R)
  have hM_pos : ∀ W R, R ∈ μ.support → 0 < M (Tfun W R) (W ∪ R) := by
    intro W R hR
    have hmem : R ∈ Finset.univ.filter (fun R' : Finset ι => Tfun W R ⊆ R' ∧ R' ⊆ W ∪ R) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.inter_subset_left, Finset.subset_union_right⟩
    have hterm_pos : 0 < (μ R).toReal * ((q : ℝ)⁻¹ ^ R.card) := by
      have hμR : 0 < (μ R).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff μ R).1 hR) (μ.apply_ne_top R)
      positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun R' : Finset ι => (μ R').toReal * ((q : ℝ)⁻¹ ^ R'.card))
        (fun R' _ => by positivity) hmem)
  let lam : Finset ι → Finset ι → ℝ := fun z t =>
    ∑ W : Finset ι, ∑ R : Finset ι,
      if W ∪ R = z ∧ Tfun W R = t then μq W * (μ R).toReal else 0
  let sig : Finset ι → Finset ι → ℝ := fun z t =>
    if (∃ R ∈ μ.support, R ⊆ z) ∧ t ⊆ chooseMin z then
      ((2 : ℝ)⁻¹ ^ (chooseMin z).card) * μq z
    else 0
  have hlam_nonneg : ∀ z t, 0 ≤ lam z t := fun z t =>
    Finset.sum_nonneg fun W _ => Finset.sum_nonneg fun R _ => by
      split_ifs
      · exact mul_nonneg (hμq_pos W).le ENNReal.toReal_nonneg
      · exact le_rfl
  have hsum4_swap : ∀ (F : Finset ι → Finset ι → Finset ι → Finset ι → ℝ),
      (∑ z : Finset ι, ∑ t : Finset ι, ∑ W : Finset ι, ∑ R : Finset ι, F z t W R) =
      ∑ W : Finset ι, ∑ R : Finset ι, ∑ z : Finset ι, ∑ t : Finset ι, F z t W R := by
    intro F
    calc ∑ z, ∑ t, ∑ W, ∑ R, F z t W R
        = ∑ z, ∑ W, ∑ t, ∑ R, F z t W R := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ W, ∑ z, ∑ t, ∑ R, F z t W R := Finset.sum_comm
      _ = ∑ W, ∑ z, ∑ R, ∑ t, F z t W R := Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ W, ∑ R, ∑ z, ∑ t, F z t W R := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hlam_sum : ∑ z : Finset ι, ∑ t : Finset ι, lam z t = 1 := by
    have hswap : ∀ W R : Finset ι,
        ∑ z : Finset ι, ∑ t : Finset ι,
          (if W ∪ R = z ∧ Tfun W R = t then μq W * (μ R).toReal else 0) =
        μq W * (μ R).toReal := by
      intro W R
      rw [Finset.sum_eq_single (W ∪ R)]
      · rw [Finset.sum_eq_single (Tfun W R)]
        · simp
        · intro t _ ht; simp [ht.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        exact Finset.sum_eq_zero fun t _ => by simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ∑ z : Finset ι, ∑ t : Finset ι, lam z t
        = ∑ W : Finset ι, ∑ R : Finset ι,
            ∑ z : Finset ι, ∑ t : Finset ι,
              (if W ∪ R = z ∧ Tfun W R = t then μq W * (μ R).toReal else 0) :=
          hsum4_swap _
      _ = ∑ W : Finset ι, ∑ R : Finset ι, μq W * (μ R).toReal :=
          Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun R _ => hswap W R
      _ = 1 := by
          simp_rw [← Finset.mul_sum, hμ_sum, mul_one, hμq_sum]
  have hsig_sum : ∑ z : Finset ι, ∑ t : Finset ι, sig z t ≤ 1 := by
    calc ∑ z : Finset ι, ∑ t : Finset ι, sig z t
        ≤ ∑ z : Finset ι, μq z := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : ∃ R ∈ μ.support, R ⊆ z
          · have hfilt : ∑ t : Finset ι, sig z t =
                ∑ t ∈ (chooseMin z).powerset,
                  ((2 : ℝ)⁻¹ ^ (chooseMin z).card) * μq z := by
              dsimp only [sig]
              simp only [hz, true_and]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext t; simp [Finset.mem_powerset]
            rw [hfilt, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
            have h2 : ((2 ^ (chooseMin z).card : ℕ) : ℝ) *
                ((2 : ℝ)⁻¹ ^ (chooseMin z).card) = 1 := by
              push_cast
              rw [← mul_pow]
              norm_num
            rw [← mul_assoc, h2, one_mul]
          · dsimp only [sig]
            simp only [hz, false_and, ↓reduceIte, Finset.sum_const_zero]
            exact (hμq_pos z).le
      _ = 1 := hμq_sum
  have hlam_le : ∀ z t, lam z t ≤ M t z * μq z := by
    intro z t
    dsimp [lam]
    rw [Finset.sum_comm]
    calc ∑ R : Finset ι, ∑ W : Finset ι,
            (if W ∪ R = z ∧ Tfun W R = t then μq W * (μ R).toReal else 0)
        ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset ι => t ⊆ R ∧ R ⊆ z),
            ∑ W ∈ Finset.univ.filter (fun W : Finset ι => W ∪ R = z),
              μq W * (μ R).toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun R _ => ?_
          by_cases hR : t ⊆ R ∧ R ⊆ z
          · simp only [hR, Finset.sum_filter]
            refine Finset.sum_le_sum fun W _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact mul_nonneg (hμq_pos W).le ENNReal.toReal_nonneg
            · exact le_rfl
          · simp only [hR, ↓reduceIte]
            refine le_of_eq (Finset.sum_eq_zero fun W _ => ?_)
            rw [ite_eq_right]
            rintro ⟨hWR, hT⟩
            exact absurd ⟨hT ▸ Finset.inter_subset_left, hWR ▸ Finset.subset_union_right⟩ hR
      _ = M t z * μq z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun R hR => ?_
          have hRz : R ⊆ z := (Finset.mem_filter.1 hR).2.2
          rw [← Finset.sum_mul]
          have hU := bernoulliSubsetPMF_union_eq q hRz
          have hqpow : (q : ℝ) ^ R.card ≠ 0 := pow_ne_zero _ hq0.ne'
          have hWsum : ∑ W ∈ Finset.univ.filter (fun W : Finset ι => W ∪ R = z), μq W =
              μq z * (q : ℝ)⁻¹ ^ R.card := by
            rw [inv_pow]
            apply mul_right_cancel₀ hqpow
            calc (∑ W ∈ Finset.univ.filter (fun W : Finset ι => W ∪ R = z), μq W) *
                    (q : ℝ) ^ R.card
                = μq z := hU
              _ = μq z * ((q : ℝ) ^ R.card)⁻¹ * (q : ℝ) ^ R.card := by
                  rw [mul_assoc, inv_mul_cancel₀ hqpow, mul_one]
          rw [hWsum]
          ring
  have hlow : -(∑ R : Finset ι, (μ R).toReal * (R.card : ℝ)) * Real.log 2 ≤
      ∑ W : Finset ι, ∑ R : Finset ι,
        μq W * (μ R).toReal * Real.log (M (Tfun W R) (W ∪ R)) := by
    have hgibbs : ∑ z : Finset ι, ∑ t : Finset ι,
        (if 0 < lam z t then lam z t * Real.log (sig z t / lam z t) else 0) ≤ 0 := by
      calc ∑ z : Finset ι, ∑ t : Finset ι,
              (if 0 < lam z t then lam z t * Real.log (sig z t / lam z t) else 0)
          ≤ ∑ z : Finset ι, ∑ t : Finset ι, (sig z t - lam z t) := by
            refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => ?_
            split_ifs with hpos
            · have hsig_pos : 0 < sig z t := by
                have hex_pair : ∃ W R, W ∪ R = z ∧ Tfun W R = t ∧ 0 < μq W * (μ R).toReal := by
                  by_contra hno
                  push Not at hno
                  have hzero : lam z t = 0 := Finset.sum_eq_zero fun W _ =>
                    Finset.sum_eq_zero fun R _ => by
                      split_ifs with hcond
                      · exact le_antisymm (hno W R hcond.1 hcond.2)
                          (mul_nonneg (hμq_pos W).le ENNReal.toReal_nonneg)
                      · rfl
                  linarith
                obtain ⟨W, R, rfl, rfl, hWRpos⟩ := hex_pair
                have hRsupp : R ∈ μ.support := by
                  rw [PMF.mem_support_iff]
                  intro h0
                  simp [h0] at hWRpos
                have hz : ∃ R' ∈ μ.support, R' ⊆ W ∪ R := ⟨R, hRsupp, Finset.subset_union_right⟩
                have ht : Tfun W R ⊆ chooseMin (W ∪ R) := Finset.inter_subset_right
                dsimp only [sig]
                simp only [hz, ht, and_self, ↓reduceIte]
                have := hμq_pos (W ∪ R)
                positivity
              have hle := Real.log_le_sub_one_of_pos (div_pos hsig_pos hpos)
              have hmul := mul_le_mul_of_nonneg_left hle hpos.le
              rwa [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at hmul
            · have hzero : lam z t = 0 := le_antisymm (not_lt.1 hpos) (hlam_nonneg z t)
              rw [hzero, sub_zero]
              dsimp [sig]
              split_ifs
              · have := hμq_pos z; positivity
              · exact le_rfl
        _ = (∑ z : Finset ι, ∑ t : Finset ι, sig z t) -
            (∑ z : Finset ι, ∑ t : Finset ι, lam z t) := by
            simp only [Finset.sum_sub_distrib]
        _ ≤ 0 := by linarith [hsig_sum, hlam_sum]
    have hlog_ge : ∀ z t, 0 < lam z t →
        -((chooseMin z).card : ℝ) * Real.log 2 - Real.log (M t z) ≤
          Real.log (sig z t / lam z t) := by
      intro z t hpos
      have hex_pair : ∃ W R, W ∪ R = z ∧ Tfun W R = t ∧ R ∈ μ.support := by
        by_contra hno
        push Not at hno
        have hzero : lam z t = 0 := Finset.sum_eq_zero fun W _ =>
          Finset.sum_eq_zero fun R _ => by
            split_ifs with hcond
            · have h0 : μ R = 0 := (PMF.apply_eq_zero_iff μ R).2 (hno W R hcond.1 hcond.2)
              simp [h0]
            · rfl
        linarith
      obtain ⟨W, R, rfl, rfl, hRsupp⟩ := hex_pair
      have hz : ∃ R' ∈ μ.support, R' ⊆ W ∪ R := ⟨R, hRsupp, Finset.subset_union_right⟩
      have ht : Tfun W R ⊆ chooseMin (W ∪ R) := Finset.inter_subset_right
      have hMpos : 0 < M (Tfun W R) (W ∪ R) := hM_pos W R hRsupp
      have hsig_eq : sig (W ∪ R) (Tfun W R) =
          (2 : ℝ)⁻¹ ^ (chooseMin (W ∪ R)).card * μq (W ∪ R) := by
        dsimp only [sig]
        simp only [hz, ht, and_self, ↓reduceIte]
      have hratio : (2 : ℝ)⁻¹ ^ (chooseMin (W ∪ R)).card / M (Tfun W R) (W ∪ R) ≤
          sig (W ∪ R) (Tfun W R) / lam (W ∪ R) (Tfun W R) := by
        rw [hsig_eq, div_le_div_iff₀ hMpos hpos]
        have hle := hlam_le (W ∪ R) (Tfun W R)
        have h2nn : 0 ≤ (2 : ℝ)⁻¹ ^ (chooseMin (W ∪ R)).card := by positivity
        nlinarith
      have hlhs_pos : 0 < (2 : ℝ)⁻¹ ^ (chooseMin (W ∪ R)).card / M (Tfun W R) (W ∪ R) := by
        positivity
      have hlog := Real.log_le_log hlhs_pos hratio
      rw [Real.log_div (by positivity) hMpos.ne', Real.log_pow, Real.log_inv] at hlog
      linarith
    have hregrp : ∀ f : Finset ι → Finset ι → ℝ,
        (∑ z : Finset ι, ∑ t : Finset ι, lam z t * f z t) =
        ∑ W : Finset ι, ∑ R : Finset ι, μq W * (μ R).toReal * f (W ∪ R) (Tfun W R) := by
      intro f
      simp only [lam, Finset.sum_mul]
      calc ∑ z : Finset ι, ∑ t : Finset ι, ∑ W : Finset ι, ∑ R : Finset ι,
              (if W ∪ R = z ∧ Tfun W R = t then μq W * (μ R).toReal else 0) * f z t
          = ∑ W : Finset ι, ∑ R : Finset ι, ∑ z : Finset ι, ∑ t : Finset ι,
              (if W ∪ R = z ∧ Tfun W R = t then μq W * (μ R).toReal * f z t else 0) := by
            simp_rw [ite_mul, zero_mul]
            exact hsum4_swap _
        _ = ∑ W : Finset ι, ∑ R : Finset ι, μq W * (μ R).toReal * f (W ∪ R) (Tfun W R) := by
            refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun R _ => ?_
            rw [Finset.sum_eq_single (W ∪ R)]
            · rw [Finset.sum_eq_single (Tfun W R)]
              · simp
              · intro t _ ht; simp [ht.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro z _ hz
              exact Finset.sum_eq_zero fun t _ => by simp [hz.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
    have hcomb : ∑ z : Finset ι, ∑ t : Finset ι,
        lam z t * (-((chooseMin z).card : ℝ) * Real.log 2 - Real.log (M t z)) ≤ 0 := by
      refine le_trans ?_ hgibbs
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => ?_
      split_ifs with hpos
      · exact mul_le_mul_of_nonneg_left (hlog_ge z t hpos) hpos.le
      · have h0 : lam z t = 0 := le_antisymm (not_lt.1 hpos) (hlam_nonneg z t)
        simp [h0]
    rw [hregrp] at hcomb
    have hmin_le : ∑ W : Finset ι, ∑ R : Finset ι,
        μq W * (μ R).toReal * ((chooseMin (W ∪ R)).card : ℝ) ≤
        ∑ R : Finset ι, (μ R).toReal * (R.card : ℝ) := by
      calc ∑ W : Finset ι, ∑ R : Finset ι,
              μq W * (μ R).toReal * ((chooseMin (W ∪ R)).card : ℝ)
          ≤ ∑ W : Finset ι, ∑ R : Finset ι, μq W * (μ R).toReal * (R.card : ℝ) := by
            refine Finset.sum_le_sum fun W _ => Finset.sum_le_sum fun R _ => ?_
            by_cases hR : R ∈ μ.support
            · have hcard := (hchoose (W ∪ R) ⟨R, hR, Finset.subset_union_right⟩).2.2 R hR
                Finset.subset_union_right
              exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcard)
                (mul_nonneg (hμq_pos W).le ENNReal.toReal_nonneg)
            · have h0 : μ R = 0 := (PMF.apply_eq_zero_iff μ R).2 hR
              simp [h0]
        _ = ∑ R : Finset ι, (μ R).toReal * (R.card : ℝ) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hμq_sum, one_mul]
    have hsplit : ∑ W : Finset ι, ∑ R : Finset ι,
        μq W * (μ R).toReal *
          (-((chooseMin (W ∪ R)).card : ℝ) * Real.log 2 - Real.log (M (Tfun W R) (W ∪ R))) =
        -(∑ W : Finset ι, ∑ R : Finset ι,
            μq W * (μ R).toReal * ((chooseMin (W ∪ R)).card : ℝ)) * Real.log 2 -
        ∑ W : Finset ι, ∑ R : Finset ι,
            μq W * (μ R).toReal * Real.log (M (Tfun W R) (W ∪ R)) := by
      have hterm : ∀ W R : Finset ι,
          μq W * (μ R).toReal *
            (-((chooseMin (W ∪ R)).card : ℝ) * Real.log 2 - Real.log (M (Tfun W R) (W ∪ R))) =
          -(μq W * (μ R).toReal * ((chooseMin (W ∪ R)).card : ℝ)) * Real.log 2 -
            μq W * (μ R).toReal * Real.log (M (Tfun W R) (W ∪ R)) := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hsplit] at hcomb
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hup_R : ∀ R ∈ μ.support,
      ∑ W : Finset ι, μq W * Real.log (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) ≤
        (R.card : ℝ) * Real.log 3 := by
    intro R hR
    have hE_Mt : ∀ t ∈ R.powerset,
        ∑ W : Finset ι, μq W * M t (W ∪ R) ≤
          (r * (q : ℝ))⁻¹ ^ t.card * (1 + (r * (q : ℝ))⁻¹) ^ (R.card - t.card) := by
      intro t ht
      have htR : t ⊆ R := Finset.mem_powerset.1 ht
      have hswap : ∑ W : Finset ι, μq W * M t (W ∪ R) =
          ∑ R' : Finset ι, if t ⊆ R' then
            (μ R').toReal * ((q : ℝ)⁻¹ ^ R'.card) *
              (∑ W ∈ Finset.univ.filter (fun W : Finset ι => R' ⊆ W ∪ R), μq W) else 0 := by
        simp only [M, Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R' _ => ?_
        by_cases htR' : t ⊆ R'
        · simp only [htR', true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun W _ => ?_
          split_ifs <;> ring
        · simp [htR']
      rw [hswap]
      have hprob : ∀ R' : Finset ι,
          ∑ W ∈ Finset.univ.filter (fun W : Finset ι => R' ⊆ W ∪ R), μq W =
            (q : ℝ) ^ (R' \ R).card := by
        intro R'
        have hfilt : Finset.univ.filter (fun W : Finset ι => R' ⊆ W ∪ R) =
            Finset.univ.filter (fun W : Finset ι => R' \ R ⊆ W) := by
          ext W
          simp [finset_sdiff_subset_iff]
        rw [hfilt]
        exact bernoulliSubsetPMF_superset q (R' \ R)
      have hsimp : ∀ R' : Finset ι,
          (q : ℝ)⁻¹ ^ R'.card * (q : ℝ) ^ (R' \ R).card = (q : ℝ)⁻¹ ^ (R' ∩ R).card := by
        intro R'
        have hcard : (R' \ R).card + (R' ∩ R).card = R'.card :=
          Finset.card_sdiff_add_card_inter R' R
        rw [← hcard, pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow, one_mul]
      have hgroup :
          (∑ R' : Finset ι, if t ⊆ R' then
            (μ R').toReal * ((q : ℝ)⁻¹ ^ R'.card) *
              (∑ W ∈ Finset.univ.filter (fun W : Finset ι => R' ⊆ W ∪ R), μq W) else 0) =
          ∑ U ∈ R.powerset.filter (fun U => t ⊆ U),
            (q : ℝ)⁻¹ ^ U.card *
              ∑ R' ∈ Finset.univ.filter (fun R' : Finset ι => R' ∩ R = U), (μ R').toReal := by
        have h1 : ∀ R' : Finset ι,
            (if t ⊆ R' then (μ R').toReal * ((q : ℝ)⁻¹ ^ R'.card) *
              (∑ W ∈ Finset.univ.filter (fun W : Finset ι => R' ⊆ W ∪ R), μq W) else 0) =
            if t ⊆ R' ∩ R then (μ R').toReal * (q : ℝ)⁻¹ ^ (R' ∩ R).card else 0 := by
          intro R'
          have hiff : t ⊆ R' ↔ t ⊆ R' ∩ R := by
            simp [Finset.subset_inter_iff, htR]
          by_cases h : t ⊆ R'
          · simp only [h, hiff.1 h, ↓reduceIte, hprob, mul_assoc, hsimp]
          · have hn : ¬t ⊆ R' ∩ R := fun hc => h (hiff.2 hc)
            simp only [h, hn, ↓reduceIte]
        simp_rw [h1]
        rw [← Finset.sum_filter]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun R' : Finset ι => t ⊆ R' ∩ R))
          (t := R.powerset.filter (fun U => t ⊆ U))
          (g := fun R' => R' ∩ R)
          (f := fun R' => (μ R').toReal * (q : ℝ)⁻¹ ^ (R' ∩ R).card)
          (fun R' hR' => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
            (Finset.mem_filter.1 hR').2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun U hU => ?_
        have htU : t ⊆ U := (Finset.mem_filter.1 hU).2
        have hfeq : (Finset.univ.filter (fun R' : Finset ι => t ⊆ R' ∩ R)).filter
            (fun R' => R' ∩ R = U) =
            Finset.univ.filter (fun R' : Finset ι => R' ∩ R = U) := by
          ext R'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ htU, h⟩⟩
        rw [hfeq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R' hR' => ?_
        rw [(Finset.mem_filter.1 hR').2, mul_comm]
      rw [hgroup]
      calc ∑ U ∈ R.powerset.filter (fun U => t ⊆ U),
              (q : ℝ)⁻¹ ^ U.card *
                ∑ R' ∈ Finset.univ.filter (fun R' : Finset ι => R' ∩ R = U), (μ R').toReal
          ≤ ∑ U ∈ R.powerset.filter (fun U => t ⊆ U), (r * (q : ℝ))⁻¹ ^ U.card := by
            refine Finset.sum_le_sum fun U _ => ?_
            have hsub : ∑ R' ∈ Finset.univ.filter (fun R' : Finset ι => R' ∩ R = U),
                (μ R').toReal ≤ (μ.toOuterMeasure {S | U ⊆ S}).toReal := by
              rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
              simp only [Set.mem_ofPred_eq]
              refine Finset.sum_le_sum fun R' _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (h1 ▸ Finset.inter_subset_left) h2
              · exact ENNReal.toReal_nonneg
              · exact le_rfl
            have hsp := hsub.trans (hμ U)
            have hle := mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ (q : ℝ)⁻¹ ^ U.card)
            refine hle.trans_eq ?_
            rw [mul_inv, mul_pow, mul_comm]
        _ = (r * (q : ℝ))⁻¹ ^ t.card *
              ∑ V ∈ (R \ t).powerset,
                (r * (q : ℝ))⁻¹ ^ V.card * (1 : ℝ) ^ ((R \ t).card - V.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij' (fun U => U \ t) (fun V => t ∪ V) ?_ ?_ ?_ ?_ ?_
            · intro U hU
              have hUR : U ⊆ R := Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1
              exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hUR subset_rfl)
            · intro V hV
              have hV' : V ⊆ R \ t := Finset.mem_powerset.1 hV
              exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
                (Finset.union_subset htR (hV'.trans Finset.sdiff_subset)),
                Finset.subset_union_left⟩
            · intro U hU
              exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hU).2
            · intro V hV
              have hdisj : Disjoint t V :=
                Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hV)
              exact Finset.union_sdiff_cancel_left hdisj
            · intro U hU
              have htU : t ⊆ U := (Finset.mem_filter.1 hU).2
              rw [one_pow, mul_one, ← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card htU]
        _ = (r * (q : ℝ))⁻¹ ^ t.card * (1 + (r * (q : ℝ))⁻¹) ^ (R.card - t.card) := by
            rw [sum_powerset_pow_mul_pow, add_comm, Finset.card_sdiff_of_subset htR]
    have hEY : ∑ W : Finset ι, μq W * (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) ≤
        (3 : ℝ) ^ R.card := by
      calc ∑ W : Finset ι, μq W * (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card)
          ≤ ∑ W : Finset ι, μq W *
              ∑ t ∈ R.powerset, M t (W ∪ R) * (r * (q : ℝ)) ^ t.card := by
            refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (hμq_pos W).le
            refine Finset.single_le_sum
              (f := fun t => M t (W ∪ R) * (r * (q : ℝ)) ^ t.card)
              (fun t _ => ?_)
              (Finset.mem_powerset.2 Finset.inter_subset_left)
            have hMnn : 0 ≤ M t (W ∪ R) := Finset.sum_nonneg fun _ _ => by positivity
            positivity
        _ = ∑ t ∈ R.powerset, (r * (q : ℝ)) ^ t.card * ∑ W : Finset ι, μq W * M t (W ∪ R) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun W _ => by ring
        _ ≤ ∑ t ∈ R.powerset, (1 : ℝ) ^ t.card * (1 + (r * (q : ℝ))⁻¹) ^ (R.card - t.card) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hrq_pos : 0 < r * (q : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left (hE_Mt t ht)
              (pow_nonneg hrq_pos.le t.card)
            refine hmul.trans_eq ?_
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrq_pos.ne', one_pow]
        _ = (1 + (1 + (r * (q : ℝ))⁻¹)) ^ R.card := sum_powerset_pow_mul_pow R _ _
        _ ≤ (3 : ℝ) ^ R.card := by
            refine pow_le_pow_left₀ (by positivity) ?_ R.card
            have hinv : (r * (q : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrq
            linarith
    have hA_pos : (0 : ℝ) < (3 : ℝ) ^ R.card := by positivity
    have hlog_step : ∑ W : Finset ι, μq W *
        Real.log ((M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) / (3 : ℝ) ^ R.card) ≤
        0 := by
      calc ∑ W : Finset ι, μq W *
              Real.log ((M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) /
                (3 : ℝ) ^ R.card)
          ≤ ∑ W : Finset ι, μq W *
              ((M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) /
                (3 : ℝ) ^ R.card - 1) := by
            refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (hμq_pos W).le
            have hYpos : 0 < M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card := by
              have := hM_pos W R hR
              positivity
            exact Real.log_le_sub_one_of_pos (div_pos hYpos hA_pos)
        _ = (∑ W : Finset ι, μq W * (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card)) /
              (3 : ℝ) ^ R.card - 1 := by
            have hterm : ∀ W : Finset ι,
                μq W * ((M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) /
                  (3 : ℝ) ^ R.card - 1) =
                (μq W * (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card)) /
                  (3 : ℝ) ^ R.card - μq W := fun _ => by ring
            simp_rw [hterm]
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, hμq_sum]
        _ ≤ 0 := by
            rw [sub_nonpos, div_le_one hA_pos]
            exact hEY
    have hrew : ∑ W : Finset ι, μq W *
        Real.log ((M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) / (3 : ℝ) ^ R.card) =
        (∑ W : Finset ι, μq W *
          Real.log (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card)) -
        (R.card : ℝ) * Real.log 3 := by
      have hterm : ∀ W : Finset ι,
          μq W * Real.log ((M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) /
            (3 : ℝ) ^ R.card) =
          μq W * Real.log (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) -
            μq W * ((R.card : ℝ) * Real.log 3) := by
        intro W
        have hYpos : 0 < M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card := by
          have := hM_pos W R hR
          positivity
        rw [Real.log_div hYpos.ne' hA_pos.ne', Real.log_pow, mul_sub]
      rw [Finset.sum_congr rfl fun W _ => hterm W, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hμq_sum, one_mul]
    linarith
  have hup_all :
      (∑ W : Finset ι, ∑ R : Finset ι,
          μq W * (μ R).toReal * Real.log (M (Tfun W R) (W ∪ R))) +
      (∑ W : Finset ι, ∑ R : Finset ι,
          μq W * (μ R).toReal * ((Tfun W R).card : ℝ)) * Real.log (r * (q : ℝ)) ≤
      (∑ R : Finset ι, (μ R).toReal * (R.card : ℝ)) * Real.log 3 := by
    have hlhs :
        (∑ W : Finset ι, ∑ R : Finset ι,
            μq W * (μ R).toReal * Real.log (M (Tfun W R) (W ∪ R))) +
        (∑ W : Finset ι, ∑ R : Finset ι,
            μq W * (μ R).toReal * ((Tfun W R).card : ℝ)) * Real.log (r * (q : ℝ)) =
        ∑ R : Finset ι, (μ R).toReal *
          ∑ W : Finset ι, μq W *
            Real.log (M (Tfun W R) (W ∪ R) * (r * (q : ℝ)) ^ (Tfun W R).card) := by
      rw [Finset.sum_mul]
      conv_lhs =>
        arg 1
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        rw [← Finset.sum_mul, Finset.sum_comm, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hR : R ∈ μ.support
      · rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        have hMp := hM_pos W R hR
        have hrqp : 0 < r * (q : ℝ) := by positivity
        rw [Real.log_mul hMp.ne' (pow_ne_zero _ hrqp.ne'), Real.log_pow]
        ring
      · have h0 : μ R = 0 := (PMF.apply_eq_zero_iff μ R).2 hR
        simp [h0]
    rw [hlhs, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    by_cases hR : R ∈ μ.support
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hup_R R hR) ENNReal.toReal_nonneg
    · have h0 : μ R = 0 := (PMF.apply_eq_zero_iff μ R).2 hR
      simp [h0]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog6]
  linarith

private noncomputable def minRemSet {ι : Type*} [DecidableEq ι]
    (ℱ : Finset (Finset ι)) (U S : Finset ι) : Finset ι :=
  let cand := ℱ.filter fun S' => S' ⊆ U ∪ S
  if h : cand.Nonempty then
    (cand.exists_min_image (fun S' => (S' \ U).card) h).choose \ U
  else ∅

private theorem minRemSet_spec {ι : Type*} [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {U S : Finset ι} (hS : S ∈ ℱ) :
    (∃ S' ∈ ℱ, S' ⊆ U ∪ S ∧ minRemSet ℱ U S = S' \ U) ∧
    minRemSet ℱ U S ⊆ S ∧
    (∀ S' ∈ ℱ, S' ⊆ U ∪ S → (minRemSet ℱ U S).card ≤ (S' \ U).card) := by
  have hne : (ℱ.filter fun S' => S' ⊆ U ∪ S).Nonempty :=
    ⟨S, Finset.mem_filter.2 ⟨hS, Finset.subset_union_right⟩⟩
  set S₀ := ((ℱ.filter fun S' => S' ⊆ U ∪ S).exists_min_image
    (fun S' => (S' \ U).card) hne).choose
  have hS₀ := ((ℱ.filter fun S' => S' ⊆ U ∪ S).exists_min_image
    (fun S' => (S' \ U).card) hne).choose_spec
  have hS₀_mem : S₀ ∈ ℱ := (Finset.mem_filter.1 hS₀.1).1
  have hS₀_sub : S₀ ⊆ U ∪ S := (Finset.mem_filter.1 hS₀.1).2
  have heq : minRemSet ℱ U S = S₀ \ U := by
    simp only [minRemSet, dite_eq_left hne, S₀]
  refine ⟨⟨S₀, hS₀_mem, hS₀_sub, heq⟩, ?_, fun S' hS' hS'sub => ?_⟩
  · rw [heq, finset_sdiff_subset_iff, Finset.union_comm]
    exact hS₀_sub
  · rw [heq]
    exact hS₀.2 S' (Finset.mem_filter.2 ⟨hS', hS'sub⟩)

private theorem spread_step_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) {r : ℝ} (hr : 0 < r)
    (hsp : IsSpread r (uniformOfFinset ℱ hℱ)) {q : I} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hrq : 36 ≤ r * (q : ℝ)) (U : Finset ι) :
    ∑ W : Finset ι, (bernoulliSubsetPMF ι q W).toReal *
        (∑ S ∈ ℱ, ((minRemSet ℱ (U ∪ W) S).card : ℝ) / (ℱ.card : ℝ)) ≤
      (1 / 2 : ℝ) * (∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ)) := by
  classical
  let μ : PMF (Finset ι) := (uniformOfFinset ℱ hℱ).map (minRemSet ℱ U)
  have hμ_sp : IsSpread r μ := by
    intro T
    have hmap : μ.toOuterMeasure {R | T ⊆ R} =
        (uniformOfFinset ℱ hℱ).toOuterMeasure {S | T ⊆ minRemSet ℱ U S} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap]
    refine le_trans ?_ (hsp T)
    rw [toOuterMeasure_uniformOfFinset_toReal, toOuterMeasure_uniformOfFinset_toReal]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun S hS => ?_))
      (Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hS ⊢
    simp only [Set.mem_ofPred_eq] at hS ⊢
    exact ⟨hS.1, hS.2.trans (minRemSet_spec hS.1).2.1⟩
  obtain ⟨chooseMin, hchoose, hstep⟩ :=
    spread_one_step hr hq0 hq1 (by linarith) hμ_sp
  have hlog36 : 2 * Real.log 6 ≤ Real.log (r * (q : ℝ)) := by
    calc 2 * Real.log 6 = Real.log (6 ^ 2) := by rw [Real.log_pow]; ring
      _ = Real.log 36 := by norm_num
      _ ≤ Real.log (r * (q : ℝ)) := Real.log_le_log (by norm_num) hrq
  have hlog_pos : 0 < Real.log (r * (q : ℝ)) := by
    have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
    linarith
  have hR_exp : ∑ R : Finset ι, (μ R).toReal * (R.card : ℝ) =
      ∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ) := by
    rw [sum_map_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ℱ)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [uniformOfFinset_apply]
      simp only [hS, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
    · intro S _ hS
      rw [uniformOfFinset_apply]
      simp only [hS, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  have hLHS_le :
      ∑ W : Finset ι, (bernoulliSubsetPMF ι q W).toReal *
          (∑ S ∈ ℱ, ((minRemSet ℱ (U ∪ W) S).card : ℝ) / (ℱ.card : ℝ)) ≤
      ∑ W : Finset ι, ∑ R : Finset ι,
          (bernoulliSubsetPMF ι q W).toReal * (μ R).toReal *
            ((R ∩ chooseMin (W ∪ R)).card : ℝ) := by
    refine Finset.sum_le_sum fun W _ => ?_
    rw [show ∑ R : Finset ι, (bernoulliSubsetPMF ι q W).toReal * (μ R).toReal *
          ((R ∩ chooseMin (W ∪ R)).card : ℝ) =
        (bernoulliSubsetPMF ι q W).toReal *
          ∑ R : Finset ι, (μ R).toReal * ((R ∩ chooseMin (W ∪ R)).card : ℝ) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [sum_map_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ℱ)]
    · refine Finset.sum_le_sum fun S hS => ?_
      rw [uniformOfFinset_apply]
      simp only [hS, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      set R := minRemSet ℱ U S
      have hRsupp : R ∈ μ.support := by
        rw [PMF.support_map]
        exact ⟨S, (mem_support_uniformOfFinset_iff hℱ S).2 hS, rfl⟩
      have hC := hchoose (W ∪ R) ⟨R, hRsupp, Finset.subset_union_right⟩
      have hC1 : chooseMin (W ∪ R) ∈ minRemSet ℱ U '' (uniformOfFinset ℱ hℱ).support := by
        rw [← PMF.support_map]
        exact hC.1
      obtain ⟨S₂, hS₂supp, hS₂eq⟩ := hC1
      have hS₂ : S₂ ∈ ℱ := (mem_support_uniformOfFinset_iff hℱ S₂).1 hS₂supp
      obtain ⟨S₃, hS₃, _, hS₃eq⟩ := (minRemSet_spec hS₂).1
      have hS₃_sub : S₃ ⊆ (U ∪ W) ∪ S := by
        intro x hx
        by_cases hxU : x ∈ U
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxU)
        · have hxC : x ∈ chooseMin (W ∪ R) := hS₂eq ▸ hS₃eq ▸ Finset.mem_sdiff.2 ⟨hx, hxU⟩
          have hxWR : x ∈ W ∪ R := hC.2.1 hxC
          rcases Finset.mem_union.1 hxWR with hxW | hxR
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxW)
          · exact Finset.mem_union_right _ ((minRemSet_spec hS).2.1 hxR)
      have hS₃_sdiff : S₃ \ (U ∪ W) ⊆ R ∩ chooseMin (W ∪ R) := by
        intro x hx
        obtain ⟨hxS₃, hxUW⟩ := Finset.mem_sdiff.1 hx
        have hxU : x ∉ U := fun h => hxUW (Finset.mem_union_left _ h)
        have hxW : x ∉ W := fun h => hxUW (Finset.mem_union_right _ h)
        have hxC : x ∈ chooseMin (W ∪ R) := hS₂eq ▸ hS₃eq ▸ Finset.mem_sdiff.2 ⟨hxS₃, hxU⟩
        have hxR : x ∈ R := (Finset.mem_union.1 (hC.2.1 hxC)).resolve_left hxW
        exact Finset.mem_inter.2 ⟨hxR, hxC⟩
      exact Nat.cast_le.2
        (((minRemSet_spec hS).2.2 S₃ hS₃ hS₃_sub).trans (Finset.card_le_card hS₃_sdiff))
    · intro S _ hS
      rw [uniformOfFinset_apply]
      simp only [hS, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  rw [hR_exp] at hstep
  have hdiv : ∑ W : Finset ι, ∑ R : Finset ι,
      (bernoulliSubsetPMF ι q W).toReal * (μ R).toReal * ((R ∩ chooseMin (W ∪ R)).card : ℝ) ≤
      (1 / 2 : ℝ) * (∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ)) := by
    have hnn : 0 ≤ ∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  exact hLHS_le.trans hdiv

private def iterUnionProb (q : I) : ℕ → I
  | 0 => ⟨0, le_rfl, zero_le_one⟩
  | m + 1 => unionProb (iterUnionProb q m) q

private theorem iterUnionProb_val_le (q : I) (m : ℕ) :
    (iterUnionProb q m : ℝ) ≤ m * (q : ℝ) := by
  induction m with
  | zero => simp [iterUnionProb]
  | succ m ih =>
    rw [iterUnionProb, unionProb_val, Nat.cast_add_one, add_mul, one_mul]
    have h1 : 0 ≤ (iterUnionProb q m : ℝ) * (q : ℝ) :=
      mul_nonneg (iterUnionProb q m).2.1 q.2.1
    nlinarith

private theorem spread_multi_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) {d : ℕ} (hd : ∀ S ∈ ℱ, S.card ≤ d)
    {r : ℝ} (hr : 0 < r) (hsp : IsSpread r (uniformOfFinset ℱ hℱ))
    {q : I} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hrq : 36 ≤ r * (q : ℝ)) (m : ℕ) :
    ∑ U : Finset ι, (bernoulliSubsetPMF ι (iterUnionProb q m) U).toReal *
        (∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ)) ≤
      ((1 / 2 : ℝ) ^ m) * (d : ℝ) := by
  induction m with
  | zero =>
    have h0 : bernoulliSubsetPMF ι (iterUnionProb q 0) = PMF.pure ∅ := by
      ext U
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
      rw [bernoulliSubsetPMF_apply_toReal]
      change ((0 : ℝ) ^ U.card * (1 - 0) ^ (Fintype.card ι - U.card)) = (PMF.pure ∅ U).toReal
      by_cases hU : U = ∅
      · subst hU; simp
      · have hpos : U.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hU)
        simp [zero_pow hpos, PMF.pure_apply, hU]
    rw [h0, pow_zero, one_mul, Finset.sum_eq_single ∅]
    · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      calc ∑ S ∈ ℱ, ((minRemSet ℱ ∅ S).card : ℝ) / (ℱ.card : ℝ)
          ≤ ∑ _S ∈ ℱ, (d : ℝ) / (ℱ.card : ℝ) := by
            refine Finset.sum_le_sum fun S hS => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact Nat.cast_le.2 ((Finset.card_le_card (minRemSet_spec hS).2.1).trans (hd S hS))
        _ = (d : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hℱ.card_pos.ne')]
    · intro U _ hU; simp [PMF.pure_apply, hU]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    rw [iterUnionProb, ← bernoulliSubsetPMF_union_indep]
    rw [sum_bind_mul]
    simp_rw [sum_map_mul]
    calc ∑ U : Finset ι, (bernoulliSubsetPMF ι (iterUnionProb q m) U).toReal *
            ∑ W : Finset ι, (bernoulliSubsetPMF ι q W).toReal *
              (∑ S ∈ ℱ, ((minRemSet ℱ (U ∪ W) S).card : ℝ) / (ℱ.card : ℝ))
        ≤ ∑ U : Finset ι, (bernoulliSubsetPMF ι (iterUnionProb q m) U).toReal *
            ((1 / 2 : ℝ) * (∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ))) := by
          refine Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
            (spread_step_exp hℱ hr hsp hq0 hq1 hrq U) ENNReal.toReal_nonneg
      _ = (1 / 2 : ℝ) * ∑ U : Finset ι, (bernoulliSubsetPMF ι (iterUnionProb q m) U).toReal *
            (∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => by ring
      _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ m) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((1 / 2 : ℝ) ^ (m + 1)) * (d : ℝ) := by rw [pow_succ]; ring

/-- **Spread Lemma**: If `ℱ` is a nonempty `r`-spread family of subsets of size at most `d`
(`d ≥ 1`) with `r ≥ 150 * log (d / ε) / p` for `p, ε ∈ (0, 1 / 2]`, then a `p`-random subset `R`
contains some member of `ℱ` with probability at least `1 - ε`. -/
theorem spread_miss_prob_le {ι : Type*} [Fintype ι]
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ S ∈ ℱ, S.card ≤ d) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {r : ℝ}
    (hr : 150 * Real.log ((d : ℝ) / ε) / (p : ℝ) ≤ r)
    (hsp : IsSpread r (uniformOfFinset ℱ hℱ)) :
    1 - ε ≤ ((bernoulliSubsetPMF ι p).toOuterMeasure {R | ∃ S ∈ ℱ, S ⊆ R}).toReal := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hde2 : (2 : ℝ) ≤ (d : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_de : Real.log 2 ≤ Real.log ((d : ℝ) / ε) := Real.log_le_log (by norm_num) hde2
  have hlog_pos : 0 < Real.log ((d : ℝ) / ε) := lt_of_lt_of_le hlog2_pos hlog_de
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let m : ℕ := Nat.ceil (Real.log ((d : ℝ) / ε) / Real.log 2)
  have hm_ge : Real.log ((d : ℝ) / ε) / Real.log 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_nat : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ Real.log ((d : ℝ) / ε) / Real.log 2 :=
      (one_le_div hlog2_pos).2 hlog_de
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := h1.trans hm_ge
    exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm_le : (m : ℝ) ≤ 3 * Real.log ((d : ℝ) / ε) := by
    have hceil : (m : ℝ) < Real.log ((d : ℝ) / ε) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_pos.le hlog2_pos.le)
    have h1le : 1 ≤ Real.log ((d : ℝ) / ε) / Real.log 2 := (one_le_div hlog2_pos).2 hlog_de
    have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
        have h := Real.exp_bound (x := (2 / 3 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        rw [abs_le] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      rw [← Real.log_exp (2 / 3 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    have hdiv_lt :
        Real.log ((d : ℝ) / ε) / Real.log 2 < (3 / 2 : ℝ) * Real.log ((d : ℝ) / ε) := by
      rw [div_lt_iff₀ hlog2_pos]
      nlinarith
    linarith
  let q : I := ⟨(p : ℝ) / m, div_nonneg hp0.le hm_pos.le,
    (div_le_one hm_pos).2 (p.2.2.trans (by exact_mod_cast hm_pos_nat))⟩
  have hq0 : 0 < (q : ℝ) := div_pos hp0 hm_pos
  have hq1 : (q : ℝ) < 1 := by
    change (p : ℝ) / m < 1
    rw [div_lt_one hm_pos]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos_nat
    linarith
  have hrq : 36 ≤ r * (q : ℝ) := by
    change 36 ≤ r * ((p : ℝ) / m)
    rw [mul_div_assoc', le_div_iff₀ hm_pos]
    have h1 : 150 * Real.log ((d : ℝ) / ε) ≤ r * (p : ℝ) := (div_le_iff₀ hp0).1 hr
    nlinarith
  have hiter_le : (iterUnionProb q m : ℝ) ≤ (p : ℝ) := by
    calc (iterUnionProb q m : ℝ) ≤ m * ((p : ℝ) / m) := iterUnionProb_val_le q m
      _ = (p : ℝ) := mul_div_cancel₀ _ hm_pos.ne'
  have hE_upper : IsUpperSet ({R : Finset ι | ∃ S ∈ ℱ, S ⊆ R}) := by
    rintro R₁ R₂ h12 ⟨S, hS, hSR⟩
    exact ⟨S, hS, hSR.trans h12⟩
  have hmono := bernoulliSubsetPMF_mono_of_isUpperSet hiter_le hE_upper
  have hmiss :
      ((bernoulliSubsetPMF ι (iterUnionProb q m)).toOuterMeasure
        {R | ∃ S ∈ ℱ, S ⊆ R}ᶜ).toReal ≤ ((1 / 2 : ℝ) ^ m) * (d : ℝ) := by
    rw [toOuterMeasure_apply_toReal]
    refine le_trans ?_ (spread_multi_step hℱ hd hr_pos hsp hq0 hq1 hrq m)
    refine Finset.sum_le_sum fun U _ => ?_
    by_cases hU : U ∈ ({R | ∃ S ∈ ℱ, S ⊆ R}ᶜ : Set (Finset ι))
    · simp only [hU, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ ∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ) := by
        calc (1 : ℝ) = ∑ _S ∈ ℱ, (1 : ℝ) / (ℱ.card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel
                  (Nat.cast_ne_zero.2 hℱ.card_pos.ne')]
          _ ≤ ∑ S ∈ ℱ, ((minRemSet ℱ U S).card : ℝ) / (ℱ.card : ℝ) := by
                refine Finset.sum_le_sum fun S hS => div_le_div_of_nonneg_right ?_
                  (Nat.cast_nonneg _)
                obtain ⟨S', hS', _, hS'eq⟩ := (minRemSet_spec hS).1
                have hne : (S' \ U).Nonempty := by
                  rw [Finset.sdiff_nonempty]
                  intro hsub
                  exact hU ⟨S', hS', hsub⟩
                have h1 : 1 ≤ (minRemSet ℱ U S).card := hS'eq ▸ hne.card_pos
                exact_mod_cast h1
      nlinarith [ENNReal.toReal_nonneg (a := bernoulliSubsetPMF ι (iterUnionProb q m) U)]
    · simp only [hU, ↓reduceIte]
      exact mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hpow_le : ((1 / 2 : ℝ) ^ m) * (d : ℝ) ≤ ε := by
    have h2m : (d : ℝ) / ε ≤ (2 : ℝ) ^ m := by
      have hlog_le : Real.log ((d : ℝ) / ε) ≤ (m : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).1 hm_ge
      rw [← Real.exp_log (div_pos hd_pos hε0)]
      calc Real.exp (Real.log ((d : ℝ) / ε))
          ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.2 hlog_le
        _ = (2 : ℝ) ^ m := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε0).1 h2m
    linarith
  have hcompl := toOuterMeasure_toReal_add_compl
    (bernoulliSubsetPMF ι (iterUnionProb q m)) {R | ∃ S ∈ ℱ, S ⊆ R}
  linarith

end Papers.arxiv_2305_04363
