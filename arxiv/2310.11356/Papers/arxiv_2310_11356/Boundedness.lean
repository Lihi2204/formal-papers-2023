module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11356.Defs
public import Papers.arxiv_2310_11356.DualAndNaslund
public import Papers.arxiv_2310_11356.RankBasics
public import Papers.arxiv_2310_11356.Fragmentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Boundedness for Two Partition Ranks

This module formalizes the general boundedness theorem for two partition families from Thomas
Karam's *The interplay between bounded ranks of tensors arising from partitions*
(`arXiv:2310.11356`, Theorem 1.9 and Section 4.2), under standard Lean axioms:

1. **Recursive inner-induction bound and reduction** (`tBound`, `inner_induction_reduction`):
   iteratively eliminates linear dependencies between the `s \ J`-factors of two split
   decompositions using a sub-order boundedness function on `s \ J`, producing jointly linearly
   independent factors at the cost of a bounded number of common-refinement terms.
2. **General subset boundedness** (`boundedness_for_two_ranks_subset`): double induction on the
   order `|s|` and the inductive index `jMaxIndex s (jMax (R₁ ∪ R₂))`, establishing a bound on
   `rRank (familyInf R₁ R₂) T` uniform across all fields `F` and finite coordinate domains `X`.
3. **Order-`d` specialization** (`boundedness_for_two_ranks`): Theorem 1.9 for order-`d` tensors
   on `∏ j : Fin d, Fin (n j)`, uniform over all fields and dimension tuples.
-/

namespace Papers.arxiv_2310_11356

universe u v

section LinearAlgebraHelpers

private theorem linearIndependent_snoc {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] {n : ℕ} {A : Fin n → V} {v : V}
    (hA : LinearIndependent F A) (hv : v ∉ Submodule.span F (Set.range A)) :
    LinearIndependent F (Fin.snoc A v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : (∑ i : Fin n, c i.castSucc • A i) + c (Fin.last n) • v = 0 := by
    simpa [Fin.sum_univ_castSucc] using hc
  have hlast : c (Fin.last n) = 0 := by
    by_contra hne
    apply hv
    have hveq : v = -(c (Fin.last n))⁻¹ • ∑ i : Fin n, c i.castSucc • A i := by
      have h1 : c (Fin.last n) • v = -(∑ i : Fin n, c i.castSucc • A i) :=
        eq_neg_of_add_eq_zero_right hsplit
      calc
        v = (c (Fin.last n))⁻¹ • (c (Fin.last n) • v) := by rw [inv_smul_smul₀ hne]
        _ = (c (Fin.last n))⁻¹ • (-(∑ i : Fin n, c i.castSucc • A i)) := by rw [h1]
        _ = -(c (Fin.last n))⁻¹ • ∑ i : Fin n, c i.castSucc • A i := by rw [smul_neg, neg_smul]
    rw [hveq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hc0 : ∀ i : Fin n, c i.castSucc = 0 := by
    rw [hlast, zero_smul, add_zero] at hsplit
    exact Fintype.linearIndependent_iff.mp hA (fun i => c i.castSucc) hsplit
  intro i
  exact Fin.lastCases hlast hc0 i

private theorem fin_append_snoc {α : Type*} {t e : ℕ}
    (A : Fin t → α) (E : Fin e → α) (v : α) :
    Fin.append A (Fin.snoc E v) = Fin.snoc (Fin.append A E) v := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hlast : Fin.last (t + e) = Fin.natAdd t (Fin.last e) := by
      ext; simp
    rw [Fin.snoc_last]
    change Fin.append A (Fin.snoc E v) (Fin.last (t + e)) = v
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · have heq : (Fin.castAdd e i₁).castSucc = Fin.castAdd (e + 1) i₁ := by
        ext; simp
      rw [heq, Fin.append_left, Fin.append_left]
    · have heq : (Fin.natAdd t i₂).castSucc = Fin.natAdd t i₂.castSucc := by
        ext; simp
      rw [heq, Fin.append_right, Fin.snoc_castSucc, Fin.append_right]

private theorem extend_linearIndependent_of_pred
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {P : V → Prop} {t c : ℕ}
    (A : Fin t → V) (C : Fin c → V)
    (hA_li : LinearIndependent F A) (hC_P : ∀ j, P (C j)) :
    ∃ (e : ℕ) (E : Fin e → V),
      e ≤ c ∧
      LinearIndependent F (Fin.append A E) ∧
      (∀ k, P (E k)) ∧
      (∀ j, C j ∈ Submodule.span F (Set.range (Fin.append A E))) := by
  induction c with
  | zero =>
    refine ⟨0, Fin.elim0, le_rfl, ?_, fun k => k.elim0, fun j => j.elim0⟩
    have hEq : Fin.append A (Fin.elim0 : Fin 0 → V) = A := by
      funext i
      simp
    rwa [hEq]
  | succ m ih =>
    rcases ih (fun j : Fin m => C j.castSucc) (fun j => hC_P j.castSucc) with
      ⟨e, E, he, hli, hEP, hspan⟩
    by_cases hmem : C (Fin.last m) ∈ Submodule.span F (Set.range (Fin.append A E))
    · refine ⟨e, E, he.trans (Nat.le_succ m), hli, hEP, fun j => ?_⟩
      exact Fin.lastCases hmem hspan j
    · refine ⟨e + 1, Fin.snoc E (C (Fin.last m)), Nat.add_le_add_right he 1, ?_, ?_, ?_⟩
      · rw [fin_append_snoc]
        exact linearIndependent_snoc hli hmem
      · intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa using hC_P (Fin.last m)
        · simpa using hEP j
      · intro j
        rw [fin_append_snoc]
        refine Fin.lastCases ?_ (fun i => ?_) j
        · exact Submodule.subset_span ⟨Fin.last (t + e), by simp⟩
        · refine Submodule.span_mono ?_ (hspan i)
          rintro _ ⟨k, rfl⟩
          exact ⟨k.castSucc, by simp⟩

private theorem mem_span_range_fin {F : Type*} [Ring F] {V : Type*} [AddCommGroup V]
    [Module F V] {n : ℕ} {A : Fin n → V} {v : V}
    (hv : v ∈ Submodule.span F (Set.range A)) :
    ∃ μ : Fin n → F, v = ∑ k : Fin n, μ k • A k := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
  rcases hv with ⟨c, rfl⟩
  refine ⟨fun k => c k, ?_⟩
  rw [Finsupp.sum_fintype]
  intro _
  exact zero_smul F _

private theorem linearIndependent_append_comm {F : Type*} [Ring F] {V : Type*} [AddCommGroup V]
    [Module F V] {a b : ℕ} {u : Fin a → V} {v : Fin b → V}
    (h : LinearIndependent F (Fin.append u v)) :
    LinearIndependent F (Fin.append v u) := by
  let e : Fin (b + a) ≃ Fin (a + b) :=
    { toFun := Fin.addCases (Fin.natAdd a) (Fin.castAdd b)
      invFun := Fin.addCases (Fin.natAdd b) (Fin.castAdd a)
      left_inv := fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
      right_inv := fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i }
  have hcomp : Fin.append v u = Fin.append u v ∘ e := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [e, Fin.append_left, Fin.append_right]
    · simp [e, Fin.append_left, Fin.append_right]
  rw [hcomp]
  exact h.comp e e.injective

private theorem linearIndependent_append_zero_left {F : Type*} [Ring F] {V : Type*}
    [AddCommGroup V] [Module F V] {t : ℕ} (A₀ : Fin 0 → V) (A : Fin t → V)
    (hA : LinearIndependent F A) :
    LinearIndependent F (Fin.append A₀ A) := by
  let e : Fin (0 + t) ≃ Fin t := finCongr (Nat.zero_add t)
  have hcomp : Fin.append A₀ A = A ∘ e := by
    funext i
    have hi : i = Fin.natAdd 0 (e i) := by ext; simp [e]
    conv_lhs => rw [hi]
    rw [Fin.append_right]
    rfl
  rw [hcomp]
  exact hA.comp e e.injective

private theorem linearIndependent_append_zero_right {F : Type*} [Ring F] {V : Type*}
    [AddCommGroup V] [Module F V] {t : ℕ} (A : Fin t → V) (A₀ : Fin 0 → V)
    (hA : LinearIndependent F A) :
    LinearIndependent F (Fin.append A A₀) := by
  have hEq : Fin.append A A₀ = A := by
    funext i
    simpa using Fin.append_left A A₀ i
  rwa [hEq]

end LinearAlgebraHelpers

section InnerInduction

public section

/-- Recursive upper bound on the number of common-refinement terms introduced during the inner
induction of the boundedness proof. -/
def tBound (Csub : ℕ → ℕ → ℕ) (k₁ k₂ : ℕ) : ℕ → ℕ
  | 0 => 0
  | τ + 1 =>
      (Finset.range (tBound Csub k₁ k₂ τ + 1)).sup fun t => t + Csub k₁ (k₂ + t)

@[simp]
theorem tBound_zero (Csub : ℕ → ℕ → ℕ) (k₁ k₂ : ℕ) :
    tBound Csub k₁ k₂ 0 = 0 := by rfl

@[simp]
theorem tBound_succ (Csub : ℕ → ℕ → ℕ) (k₁ k₂ τ : ℕ) :
    tBound Csub k₁ k₂ (τ + 1) =
      (Finset.range (tBound Csub k₁ k₂ τ + 1)).sup fun t => t + Csub k₁ (k₂ + t) := by rfl

theorem le_tBound_succ (Csub : ℕ → ℕ → ℕ) (k₁ k₂ τ t : ℕ)
    (ht : t ≤ tBound Csub k₁ k₂ τ) :
    t + Csub k₁ (k₂ + t) ≤ tBound Csub k₁ k₂ (τ + 1) := by
  rw [tBound_succ]
  exact Finset.le_sup (f := fun x => x + Csub k₁ (k₂ + x))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

theorem tBound_le_succ (Csub : ℕ → ℕ → ℕ) (k₁ k₂ τ : ℕ) :
    tBound Csub k₁ k₂ τ ≤ tBound Csub k₁ k₂ (τ + 1) :=
  (Nat.le_add_right _ _).trans (le_tBound_succ Csub k₁ k₂ τ _ le_rfl)

theorem tBound_mono (Csub : ℕ → ℕ → ℕ) (k₁ k₂ : ℕ) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂) :
    tBound Csub k₁ k₂ τ₁ ≤ tBound Csub k₁ k₂ τ₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tBound_le_succ Csub k₁ k₂ _)

end

private theorem sum_mulSplit_append_zero {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {F : Type*} [CommRing F] {s J : Finset ι} (hJ : J ⊆ s) {t e : ℕ}
    (A : Fin t → Tensor X F (s \ J)) (E : Fin e → Tensor X F (s \ J))
    (B : Fin t → Tensor X F J) :
    ∑ k : Fin (t + e), mulSplit hJ (Fin.append A E k) (Fin.append B 0 k) =
      ∑ i : Fin t, mulSplit hJ (A i) (B i) := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin t,
      mulSplit hJ (Fin.append A E (Fin.castAdd e i)) (Fin.append B 0 (Fin.castAdd e i))) =
      ∑ i : Fin t, mulSplit hJ (A i) (B i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  have h2 : (∑ k : Fin e,
      mulSplit hJ (Fin.append A E (Fin.natAdd t k)) (Fin.append B 0 (Fin.natAdd t k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    funext x
    simp [mulSplit_apply, Fin.append_right]
  rw [h1, h2, add_zero]

private theorem inner_induction_aux
    {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*} [Field F]
    {s J : Finset ι} (hJ : J ⊆ s) (hsJ : (s \ J).Nonempty)
    {R₁ R₂ : Finset (Finpartition s)}
    (Csub : ℕ → ℕ → ℕ)
    (hCsub : (R_comp R₁ J).Nonempty → (R_comp R₂ J).Nonempty →
      ∀ (a b : ℕ) (D : Tensor X F (s \ J)),
        HasRRankLe (R_comp R₁ J) a D → HasRRankLe (R_comp R₂ J) b D →
        HasRRankLe (familyInf (R_comp R₁ J) (R_comp R₂ J)) (Csub a b) D)
    {k₁ k₂ : ℕ} :
    ∀ (n p₁ p₂ τ t : ℕ), p₁ + p₂ = n → p₁ ≤ k₁ → p₂ ≤ k₂ →
      t ≤ tBound Csub k₁ k₂ τ →
      ∀ (A₁ : Fin p₁ → Tensor X F (s \ J)) (B₁ : Fin p₁ → Tensor X F J)
        (A₂ : Fin p₂ → Tensor X F (s \ J)) (B₂ : Fin p₂ → Tensor X F J)
        (A : Fin t → Tensor X F (s \ J)) (B₁A B₂A : Fin t → Tensor X F J),
        (∀ i, HasRRankOne (R_comp R₁ J) (A₁ i)) →
        (∀ i, HasRRankOne (R_comp R₂ J) (A₂ i)) →
        (∀ i, HasRRankOne (familyInf (R_comp R₁ J) (R_comp R₂ J)) (A i)) →
        LinearIndependent F A →
        ∃ (p₁' p₂' t' : ℕ)
          (A₁' : Fin p₁' → Tensor X F (s \ J)) (B₁' : Fin p₁' → Tensor X F J)
          (A₂' : Fin p₂' → Tensor X F (s \ J)) (B₂' : Fin p₂' → Tensor X F J)
          (A' : Fin t' → Tensor X F (s \ J)) (B₁A' B₂A' : Fin t' → Tensor X F J),
          p₁' ≤ p₁ ∧ p₂' ≤ p₂ ∧ t' ≤ tBound Csub k₁ k₂ (τ + p₁ + p₂) ∧
          (∀ i, HasRRankOne (R_comp R₁ J) (A₁' i)) ∧
          (∀ i, HasRRankOne (R_comp R₂ J) (A₂' i)) ∧
          (∀ i, HasRRankOne (familyInf (R_comp R₁ J) (R_comp R₂ J)) (A' i)) ∧
          LinearIndependent F (Fin.append (Fin.append A₁' A') A₂') ∧
          ∑ i, mulSplit hJ (A₁ i) (B₁ i) + ∑ i, mulSplit hJ (A i) (B₁A i) =
            ∑ i, mulSplit hJ (A₁' i) (B₁' i) + ∑ i, mulSplit hJ (A' i) (B₁A' i) ∧
          ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ i, mulSplit hJ (A i) (B₂A i) =
            ∑ i, mulSplit hJ (A₂' i) (B₂' i) + ∑ i, mulSplit hJ (A' i) (B₂A' i) := by
  intro n
  induction n with
  | zero =>
    intro p₁ p₂ τ t hsum _ _ ht A₁ B₁ A₂ B₂ A B₁A B₂A hA₁ hA₂ hA hAli
    have hp₁ : p₁ = 0 := by omega
    have hp₂ : p₂ = 0 := by omega
    subst hp₁ hp₂
    refine ⟨0, 0, t, A₁, B₁, A₂, B₂, A, B₁A, B₂A, le_rfl, le_rfl, by simpa using ht,
      hA₁, hA₂, hA, ?_, rfl, rfl⟩
    exact linearIndependent_append_zero_right _ A₂
      (linearIndependent_append_zero_left A₁ A hAli)
  | succ m ih =>
    intro p₁ p₂ τ t hsum hp₁ hp₂ ht A₁ B₁ A₂ B₂ A B₁A B₂A hA₁ hA₂ hA hAli
    by_cases hli : LinearIndependent F (Fin.append (Fin.append A₁ A) A₂)
    · refine ⟨p₁, p₂, t, A₁, B₁, A₂, B₂, A, B₁A, B₂A, le_rfl, le_rfl, ?_,
        hA₁, hA₂, hA, hli, rfl, rfl⟩
      exact ht.trans (tBound_mono Csub k₁ k₂ (by omega))
    · rw [Fintype.not_linearIndependent_iff] at hli
      rcases hli with ⟨w, hwsum, i_nz, hwnz⟩
      let α : Fin p₁ → F := fun i => w (Fin.castAdd p₂ (Fin.castAdd t i))
      let γ : Fin t → F := fun i => w (Fin.castAdd p₂ (Fin.natAdd p₁ i))
      let β : Fin p₂ → F := fun i => w (Fin.natAdd (p₁ + t) i)
      have hrel : (∑ i, α i • A₁ i) + (∑ i, γ i • A i) + (∑ i, β i • A₂ i) = 0 := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add] at hwsum
        simpa [α, γ, β, Fin.append_left, Fin.append_right] using hwsum
      by_cases hα : ∃ i₀ : Fin p₁, α i₀ ≠ 0
      · rcases hα with ⟨i₀, hα₀⟩
        cases p₁ with
        | zero => exact i₀.elim0
        | succ q₁ =>
          let D : Tensor X F (s \ J) := ∑ i, α i • A₁ i
          have hD_rhs : D = (∑ i, (-β i) • A₂ i) + ∑ i, (-γ i) • A i := by
            have h1 : D = -((∑ i, γ i • A i) + ∑ i, β i • A₂ i) := by
              have hrel' : D + ((∑ i, γ i • A i) + ∑ i, β i • A₂ i) = 0 := by
                simpa [D, add_assoc] using hrel
              exact eq_neg_of_add_eq_zero_left hrel'
            rw [h1, neg_add, add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
            simp [neg_smul]
          have hExt : ∃ (e : ℕ) (E : Fin e → Tensor X F (s \ J)),
              t + e ≤ tBound Csub k₁ k₂ (τ + 1) ∧
              LinearIndependent F (Fin.append A E) ∧
              (∀ k, HasRRankOne (familyInf (R_comp R₁ J) (R_comp R₂ J)) (E k)) ∧
              D ∈ Submodule.span F (Set.range (Fin.append A E)) := by
            cases p₂ with
            | zero =>
              refine ⟨0, Fin.elim0, ?_, ?_, fun k => k.elim0, ?_⟩
              · simpa using ht.trans (tBound_le_succ Csub k₁ k₂ τ)
              · exact linearIndependent_append_zero_right A Fin.elim0 hAli
              · have hDγ : D = ∑ i : Fin t, (-γ i) • A i := by
                  simpa using hD_rhs
                rw [hDγ]
                refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
                exact Submodule.subset_span ⟨Fin.castAdd 0 i, by simp⟩
            | succ q₂ =>
              have hR₁comp : (R_comp R₁ J).Nonempty := by
                rcases (hasRRankOne_def _ _).mp (hA₁ ⟨0, Nat.zero_lt_succ q₁⟩) with ⟨P, hP, _⟩
                exact ⟨P, hP⟩
              have hR₂comp : (R_comp R₂ J).Nonempty := by
                rcases (hasRRankOne_def _ _).mp (hA₂ ⟨0, Nat.zero_lt_succ q₂⟩) with ⟨P, hP, _⟩
                exact ⟨P, hP⟩
              have hD₁ : HasRRankLe (R_comp R₁ J) k₁ D := by
                have hlen : HasRRankLe (R_comp R₁ J) (q₁ + 1) D :=
                  (hasRRankLe_def _ _ _).mpr
                    ⟨fun i => α i • A₁ i, fun i => hasRRankOne_smul hsJ (α i) (hA₁ i), rfl⟩
                exact hasRRankLe_mono_rank hsJ hR₁comp hp₁ hlen
              have hD₂ : HasRRankLe (R_comp R₂ J) (k₂ + t) D := by
                have hpart1 : HasRRankLe (R_comp R₂ J) k₂ (∑ i, (-β i) • A₂ i) := by
                  have hlen : HasRRankLe (R_comp R₂ J) (q₂ + 1) (∑ i, (-β i) • A₂ i) :=
                    (hasRRankLe_def _ _ _).mpr
                      ⟨fun i => (-β i) • A₂ i,
                        fun i => hasRRankOne_smul hsJ (-β i) (hA₂ i), rfl⟩
                  exact hasRRankLe_mono_rank hsJ hR₂comp hp₂ hlen
                have hpart2 : HasRRankLe (R_comp R₂ J) t (∑ i, (-γ i) • A i) :=
                  (hasRRankLe_def _ _ _).mpr
                    ⟨fun i => (-γ i) • A i,
                      fun i => hasRRankOne_smul hsJ (-γ i)
                        (hasRRankOne_mono (familyInf_refines_right _ _) (hA i)),
                      rfl⟩
                rw [hD_rhs]
                exact hasRRankLe_add hpart1 hpart2
              have hD_inf := hCsub hR₁comp hR₂comp k₁ (k₂ + t) D hD₁ hD₂
              rcases (hasRRankLe_def _ _ _).mp hD_inf with ⟨C, hC, hDsum⟩
              rcases extend_linearIndependent_of_pred A C hAli hC with
                ⟨e, E, he, hli', hEP, hCspan⟩
              refine ⟨e, E, ?_, hli', hEP, ?_⟩
              · exact (Nat.add_le_add_left he t).trans (le_tBound_succ Csub k₁ k₂ τ t ht)
              · rw [hDsum]
                exact Submodule.sum_mem _ fun j _ => hCspan j
          rcases hExt with ⟨e, E, hte_le, hAnew_li, hEP, hDspan⟩
          let Anew : Fin (t + e) → Tensor X F (s \ J) := Fin.append A E
          have hAnew_rank :
              ∀ k, HasRRankOne (familyInf (R_comp R₁ J) (R_comp R₂ J)) (Anew k) := by
            intro k
            refine Fin.addCases (fun i => ?_) (fun j => ?_) k
            · simpa [Anew, Fin.append_left] using hA i
            · simpa [Anew, Fin.append_right] using hEP j
          rcases mem_span_range_fin hDspan with ⟨μ, hDμ⟩
          have hA₁i₀ : A₁ i₀ =
              (∑ k : Fin (t + e), ((α i₀)⁻¹ * μ k) • Anew k) +
              ∑ j : Fin q₁, (-(α i₀)⁻¹ * α (i₀.succAbove j)) • A₁ (i₀.succAbove j) := by
            have hsplit : α i₀ • A₁ i₀ +
                ∑ j : Fin q₁, α (i₀.succAbove j) • A₁ (i₀.succAbove j) =
                ∑ k : Fin (t + e), μ k • Anew k := by
              rw [← Fin.sum_univ_succAbove (fun i => α i • A₁ i) i₀]
              exact hDμ
            have h1 : α i₀ • A₁ i₀ =
                (∑ k : Fin (t + e), μ k • Anew k) -
                ∑ j : Fin q₁, α (i₀.succAbove j) • A₁ (i₀.succAbove j) :=
              eq_sub_of_add_eq hsplit
            have h2 := congrArg ((α i₀)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hα₀, one_smul, smul_sub, Finset.smul_sum,
              Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib] at h2
            rw [h2]
            congr 1
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [smul_smul]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [smul_smul, ← neg_smul, neg_mul]
          let A₁_next : Fin q₁ → Tensor X F (s \ J) := fun j => A₁ (i₀.succAbove j)
          let B₁_next : Fin q₁ → Tensor X F J :=
            fun j => B₁ (i₀.succAbove j) + (-(α i₀)⁻¹ * α (i₀.succAbove j)) • B₁ i₀
          let B₁A_next : Fin (t + e) → Tensor X F J :=
            fun k => Fin.append B₁A 0 k + ((α i₀)⁻¹ * μ k) • B₁ i₀
          let B₂A_next : Fin (t + e) → Tensor X F J := Fin.append B₂A 0
          have hEq1 : ∑ i, mulSplit hJ (A₁ i) (B₁ i) + ∑ i, mulSplit hJ (A i) (B₁A i) =
              ∑ j, mulSplit hJ (A₁_next j) (B₁_next j) +
              ∑ k, mulSplit hJ (Anew k) (B₁A_next k) := by
            have hpad := (sum_mulSplit_append_zero hJ A E B₁A).symm
            rw [hpad]
            funext x
            simp only [Pi.add_apply, Finset.sum_apply, mulSplit_apply]
            rw [Fin.sum_univ_succAbove
              (fun i => A₁ i (restrict Finset.sdiff_subset x) * B₁ i (restrict hJ x)) i₀]
            rw [hA₁i₀, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, add_mul,
              Finset.sum_mul, Finset.sum_mul]
            have hsum_A₁ :
                (∑ j : Fin q₁, A₁_next j (restrict Finset.sdiff_subset x) *
                  B₁_next j (restrict hJ x)) =
                (∑ j : Fin q₁,
                  A₁ (i₀.succAbove j) (restrict Finset.sdiff_subset x) *
                    B₁ (i₀.succAbove j) (restrict hJ x)) +
                (∑ j : Fin q₁,
                  ((-(α i₀)⁻¹ * α (i₀.succAbove j)) • A₁ (i₀.succAbove j))
                    (restrict Finset.sdiff_subset x) * B₁ i₀ (restrict hJ x)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [A₁_next, B₁_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            have hsum_Anew :
                (∑ k : Fin (t + e), Anew k (restrict Finset.sdiff_subset x) *
                  B₁A_next k (restrict hJ x)) =
                (∑ k : Fin (t + e), Anew k (restrict Finset.sdiff_subset x) *
                  Fin.append B₁A 0 k (restrict hJ x)) +
                (∑ k : Fin (t + e),
                  (((α i₀)⁻¹ * μ k) • Anew k) (restrict Finset.sdiff_subset x) *
                    B₁ i₀ (restrict hJ x)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [B₁A_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hsum_A₁, hsum_Anew]
            ring
          have hEq2 : ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ i, mulSplit hJ (A i) (B₂A i) =
              ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ k, mulSplit hJ (Anew k) (B₂A_next k) := by
            congr 1
            exact (sum_mulSplit_append_zero hJ A E B₂A).symm
          rcases ih q₁ p₂ (τ + 1) (t + e) (by omega) (by omega) hp₂ hte_le
              A₁_next B₁_next A₂ B₂ Anew B₁A_next B₂A_next
              (fun j => hA₁ (i₀.succAbove j)) hA₂ hAnew_rank hAnew_li with
            ⟨p₁', p₂', t', A₁', B₁', A₂', B₂', A', B₁A', B₂A',
              hp₁', hp₂', ht', hA₁', hA₂', hA', hli', hSum1', hSum2'⟩
          refine ⟨p₁', p₂', t', A₁', B₁', A₂', B₂', A', B₁A', B₂A',
            hp₁'.trans (Nat.le_succ q₁), hp₂', ?_,
            hA₁', hA₂', hA', hli', hEq1.trans hSum1', hEq2.trans hSum2'⟩
          have hτ : τ + 1 + q₁ + p₂ = τ + (q₁ + 1) + p₂ := by omega
          rwa [hτ] at ht'
      · push Not at hα
        have hβ : ∃ i₀ : Fin p₂, β i₀ ≠ 0 := by
          by_contra hβ0
          push Not at hβ0
          have hγsum : ∑ i, γ i • A i = 0 := by
            have hαsum : ∑ i, α i • A₁ i = 0 := Finset.sum_eq_zero fun i _ => by simp [hα i]
            have hβsum : ∑ i, β i • A₂ i = 0 := Finset.sum_eq_zero fun i _ => by simp [hβ0 i]
            simpa [hαsum, hβsum] using hrel
          have hγ0 : ∀ i, γ i = 0 := Fintype.linearIndependent_iff.mp hAli γ hγsum
          have hw0 : w i_nz = 0 := by
            refine Fin.addCases (fun j => ?_) (fun j => hβ0 j) i_nz
            exact Fin.addCases (fun i => hα i) (fun i => hγ0 i) j
          exact hwnz hw0
        rcases hβ with ⟨i₀, hβ₀⟩
        cases p₂ with
        | zero => exact i₀.elim0
        | succ q₂ =>
          have hrel₂ : (∑ i, γ i • A i) + (∑ i, β i • A₂ i) = 0 := by
            have hαsum : ∑ i, α i • A₁ i = 0 := Finset.sum_eq_zero fun i _ => by simp [hα i]
            simpa [hαsum] using hrel
          have hA₂i₀ : A₂ i₀ =
              (∑ i : Fin t, (-(β i₀)⁻¹ * γ i) • A i) +
              ∑ j : Fin q₂, (-(β i₀)⁻¹ * β (i₀.succAbove j)) • A₂ (i₀.succAbove j) := by
            have hsplit : β i₀ • A₂ i₀ +
                ((∑ i : Fin t, γ i • A i) +
                  ∑ j : Fin q₂, β (i₀.succAbove j) • A₂ (i₀.succAbove j)) = 0 := by
              rw [Fin.sum_univ_succAbove (fun i => β i • A₂ i) i₀] at hrel₂
              abel_nf at hrel₂ ⊢
              exact hrel₂
            have h1 : β i₀ • A₂ i₀ =
                -((∑ i : Fin t, γ i • A i) +
                  ∑ j : Fin q₂, β (i₀.succAbove j) • A₂ (i₀.succAbove j)) :=
              eq_neg_of_add_eq_zero_left hsplit
            have h2 := congrArg ((β i₀)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hβ₀, one_smul, smul_neg, smul_add, neg_add,
              Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
              ← Finset.sum_neg_distrib] at h2
            rw [h2]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, ← neg_smul, neg_mul]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [smul_smul, ← neg_smul, neg_mul]
          let A₂_next : Fin q₂ → Tensor X F (s \ J) := fun j => A₂ (i₀.succAbove j)
          let B₂_next : Fin q₂ → Tensor X F J :=
            fun j => B₂ (i₀.succAbove j) + (-(β i₀)⁻¹ * β (i₀.succAbove j)) • B₂ i₀
          let B₂A_next : Fin t → Tensor X F J :=
            fun i => B₂A i + (-(β i₀)⁻¹ * γ i) • B₂ i₀
          have hEq2 : ∑ i, mulSplit hJ (A₂ i) (B₂ i) + ∑ i, mulSplit hJ (A i) (B₂A i) =
              ∑ j, mulSplit hJ (A₂_next j) (B₂_next j) + ∑ i, mulSplit hJ (A i) (B₂A_next i) := by
            funext x
            simp only [Pi.add_apply, Finset.sum_apply, mulSplit_apply]
            rw [Fin.sum_univ_succAbove
              (fun i => A₂ i (restrict Finset.sdiff_subset x) * B₂ i (restrict hJ x)) i₀]
            rw [hA₂i₀, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, add_mul,
              Finset.sum_mul, Finset.sum_mul]
            have hsum_A₂ :
                (∑ j : Fin q₂, A₂_next j (restrict Finset.sdiff_subset x) *
                  B₂_next j (restrict hJ x)) =
                (∑ j : Fin q₂,
                  A₂ (i₀.succAbove j) (restrict Finset.sdiff_subset x) *
                    B₂ (i₀.succAbove j) (restrict hJ x)) +
                (∑ j : Fin q₂,
                  ((-(β i₀)⁻¹ * β (i₀.succAbove j)) • A₂ (i₀.succAbove j))
                    (restrict Finset.sdiff_subset x) * B₂ i₀ (restrict hJ x)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [A₂_next, B₂_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            have hsum_A :
                (∑ i : Fin t, A i (restrict Finset.sdiff_subset x) *
                  B₂A_next i (restrict hJ x)) =
                (∑ i : Fin t, A i (restrict Finset.sdiff_subset x) * B₂A i (restrict hJ x)) +
                (∑ i : Fin t,
                  ((-(β i₀)⁻¹ * γ i) • A i) (restrict Finset.sdiff_subset x) *
                    B₂ i₀ (restrict hJ x)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [B₂A_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hsum_A₂, hsum_A]
            ring
          rcases ih p₁ q₂ (τ + 1) t (by omega) hp₁ (by omega)
              (ht.trans (tBound_le_succ Csub k₁ k₂ τ))
              A₁ B₁ A₂_next B₂_next A B₁A B₂A_next
              hA₁ (fun j => hA₂ (i₀.succAbove j)) hA hAli with
            ⟨p₁', p₂', t', A₁', B₁', A₂', B₂', A', B₁A', B₂A',
              hp₁', hp₂', ht', hA₁', hA₂', hA', hli', hSum1', hSum2'⟩
          refine ⟨p₁', p₂', t', A₁', B₁', A₂', B₂', A', B₁A', B₂A',
            hp₁', hp₂'.trans (Nat.le_succ q₂), ?_,
            hA₁', hA₂', hA', hli', hSum1', hEq2.trans hSum2'⟩
          have hτ : τ + 1 + p₁ + q₂ = τ + p₁ + (q₂ + 1) := by omega
          rwa [hτ] at ht'

public section

/-- Inner induction reduction: given `R₁`- and `R₂`-split parts along `J ⊆ s` and a sub-order
bound `Csub` on `s \ J`, iteratively eliminates linear dependencies among the `s \ J`-factors
until the remaining `R₁`-factors, common-refinement factors `A`, and `R₂`-factors are jointly
linearly independent, with the number of common-refinement terms bounded by
`tBound Csub k₁ k₂ (k₁ + k₂)`. -/
theorem inner_induction_reduction
    {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*} [Field F]
    {s J : Finset ι} (hJ : J ⊆ s) (hsJ : (s \ J).Nonempty)
    {R₁ R₂ : Finset (Finpartition s)}
    (Csub : ℕ → ℕ → ℕ)
    (hCsub : (R_comp R₁ J).Nonempty → (R_comp R₂ J).Nonempty →
      ∀ (a b : ℕ) (D : Tensor X F (s \ J)),
        HasRRankLe (R_comp R₁ J) a D → HasRRankLe (R_comp R₂ J) b D →
        HasRRankLe (familyInf (R_comp R₁ J) (R_comp R₂ J)) (Csub a b) D)
    {k₁ k₂ r₁ r₂ : ℕ} (hr₁ : r₁ ≤ k₁) (hr₂ : r₂ ≤ k₂)
    (A₁ : Fin r₁ → Tensor X F (s \ J)) (B₁ : Fin r₁ → Tensor X F J)
    (A₂ : Fin r₂ → Tensor X F (s \ J)) (B₂ : Fin r₂ → Tensor X F J)
    (hA₁ : ∀ i, HasRRankOne (R_comp R₁ J) (A₁ i))
    (hA₂ : ∀ i, HasRRankOne (R_comp R₂ J) (A₂ i)) :
    ∃ (p₁ p₂ t : ℕ)
      (A₁' : Fin p₁ → Tensor X F (s \ J)) (B₁' : Fin p₁ → Tensor X F J)
      (A₂' : Fin p₂ → Tensor X F (s \ J)) (B₂' : Fin p₂ → Tensor X F J)
      (A : Fin t → Tensor X F (s \ J)) (B₁A B₂A : Fin t → Tensor X F J),
      p₁ ≤ r₁ ∧ p₂ ≤ r₂ ∧ t ≤ tBound Csub k₁ k₂ (k₁ + k₂) ∧
      (∀ i, HasRRankOne (R_comp R₁ J) (A₁' i)) ∧
      (∀ i, HasRRankOne (R_comp R₂ J) (A₂' i)) ∧
      (∀ i, HasRRankOne (familyInf (R_comp R₁ J) (R_comp R₂ J)) (A i)) ∧
      LinearIndependent F (Fin.append (Fin.append A₁' A) A₂') ∧
      ∑ i, mulSplit hJ (A₁ i) (B₁ i) =
        ∑ i, mulSplit hJ (A₁' i) (B₁' i) + ∑ i, mulSplit hJ (A i) (B₁A i) ∧
      ∑ i, mulSplit hJ (A₂ i) (B₂ i) =
        ∑ i, mulSplit hJ (A₂' i) (B₂' i) + ∑ i, mulSplit hJ (A i) (B₂A i) := by
  rcases inner_induction_aux hJ hsJ Csub hCsub (r₁ + r₂) r₁ r₂ 0 0 rfl hr₁ hr₂ le_rfl
      A₁ B₁ A₂ B₂ Fin.elim0 Fin.elim0 Fin.elim0 hA₁ hA₂ (fun i => i.elim0)
      linearIndependent_empty_type with
    ⟨p₁, p₂, t, A₁', B₁', A₂', B₂', A, B₁A, B₂A,
      hp₁, hp₂, ht, hA₁', hA₂', hA, hli, hSum1, hSum2⟩
  refine ⟨p₁, p₂, t, A₁', B₁', A₂', B₂', A, B₁A, B₂A,
    hp₁, hp₂, ht.trans (tBound_mono Csub k₁ k₂ (by omega)), hA₁', hA₂', hA, hli, ?_, ?_⟩
  · simpa using hSum1
  · simpa using hSum2

end

end InnerInduction

section OuterInduction

private theorem top_notMem_of_familyRefines {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {R' R : Finset (Finpartition s)} (hRef : FamilyRefines R' R)
    (hTop : (⊤ : Finpartition s) ∉ R) : (⊤ : Finpartition s) ∉ R' := by
  intro hmem
  rcases (familyRefines_def R' R).mp hRef ⊤ hmem with ⟨P, hPR, hle⟩
  exact hTop (top_le_iff.mp hle ▸ hPR)

private theorem eq_top_of_mem_parts {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {P : Finpartition s} (hsP : s ∈ P.parts) : P = ⊤ := by
  have hsne : s.Nonempty := P.nonempty_of_mem_parts hsP
  apply Finpartition.ext
  ext K
  constructor
  · intro hKP
    have hKeq : K = s := by
      by_contra hne
      have hdisj : Disjoint K s := P.disjoint hKP hsP hne
      have hKe : K = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸
        (Finset.inter_eq_left.mpr (P.subset hKP)).symm
      exact P.ne_bot hKP hKe
    rw [hKeq]
    rcases (⊤ : Finpartition s).parts_nonempty hsne.ne_empty with ⟨L, hL⟩
    have hLs : L = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hL)
    exact hLs ▸ hL
  · intro hKtop
    have hKs : K = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hKtop)
    exact hKs ▸ hsP

private theorem jMax_card_lt_of_top_notMem {ι : Type*} [LinearOrder ι] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (hTop : (⊤ : Finpartition s) ∉ R) :
    (jMax R hR hs).card < s.card := by
  rcases mem_allParts.mp (jMax_mem R hR hs) with ⟨P, hPR, hJP⟩
  have hJsub : jMax R hR hs ⊆ s := P.subset hJP
  have hJne : jMax R hR hs ≠ s := by
    intro hJs
    rw [hJs] at hJP
    have hPtop : P = ⊤ := eq_top_of_mem_parts hJP
    exact hTop (hPtop ▸ hPR)
  exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hJsub, hJne⟩)

private theorem jMax_congr {ι : Type*} [LinearOrder ι] {s : Finset ι} (hs : s.Nonempty)
    {R₁ R₂ : Finset (Finpartition s)} (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    (hEq : R₁ = R₂) :
    jMax R₁ hR₁ hs = jMax R₂ hR₂ hs := by
  subst hEq
  rfl

private theorem eq_R_tr_of_union_eq_R_tr {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {R₁ R₂ : Finset (Finpartition s)} (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    (hU : R₁ ∪ R₂ = R_tr s) :
    R₁ = R_tr s ∧ R₂ = R_tr s := by
  have hsub : ∀ {R : Finset (Finpartition s)}, R.Nonempty → R ⊆ R_tr s → R = R_tr s := by
    intro R hR hsub
    ext P
    rw [mem_R_tr]
    constructor
    · intro hP; exact mem_R_tr.mp (hsub hP)
    · rintro rfl
      rcases hR with ⟨Q, hQ⟩
      have hQbot : Q = ⊥ := mem_R_tr.mp (hsub hQ)
      exact hQbot ▸ hQ
  exact ⟨hsub hR₁ (hU ▸ Finset.subset_union_left),
    hsub hR₂ (hU ▸ Finset.subset_union_right)⟩

private theorem familyInf_R_tr {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    familyInf (R_tr s) (R_tr s) = R_tr s := by
  ext P
  simp [mem_familyInf, mem_R_tr, eq_comm]

public section

/-- General boundedness for two partition families on any nonempty coordinate subset
`s : Finset ι`: there exists `C : ℕ`, uniform over all fields `F : Type u` and all finite
coordinate types `X : ι → Type v`, such that `rRank R₁ T ≤ k₁` and `rRank R₂ T ≤ k₂` imply
`rRank (familyInf R₁ R₂) T ≤ C`. -/
theorem boundedness_for_two_ranks_subset
    {ι : Type*} [LinearOrder ι] {s : Finset ι} (hs : s.Nonempty)
    (R₁ R₂ : Finset (Finpartition s)) (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    (k₁ k₂ : ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {X : ι → Type v} [∀ j, Finite (X j)]
      (T : Tensor X F s),
      rRank R₁ T ≤ k₁ → rRank R₂ T ≤ k₂ → rRank (familyInf R₁ R₂) T ≤ C := by
  have hmain :
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (s : Finset ι), s.card = d →
          ∀ (R₁ R₂ : Finset (Finpartition s)), R₁.Nonempty → R₂.Nonempty →
            ∀ (k₁ k₂ : ℕ),
              ∃ C : ℕ, ∀ {F : Type u} [Field F] {X : ι → Type v} [∀ j, Finite (X j)]
                (T : Tensor X F s),
                rRank R₁ T ≤ k₁ → rRank R₂ T ≤ k₂ → rRank (familyInf R₁ R₂) T ≤ C := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro hd s hscard R₁ R₂ hR₁ hR₂ k₁ k₂
      have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hd1 : d = 1
      · refine ⟨1, fun {F} _ {X} _ T _ _ => ?_⟩
        classical
        rw [rRank_of_card_eq_one (hscard.trans hd1) (familyInf_nonempty hR₁ hR₂) T]
        split_ifs <;> omega
      · have hs2 : 2 ≤ s.card := by omega
        by_cases hTop₁ : (⊤ : Finpartition s) ∈ R₁
        · refine ⟨k₂, fun {F} _ {X} _ T _ h₂ => ?_⟩
          have hsub : R₂ ⊆ familyInf R₁ R₂ := fun P hP =>
            mem_familyInf.mpr ⟨⊤, hTop₁, P, hP, top_inf_eq P⟩
          exact (refinements_do_not_decrease_rank hsne hR₂
            (familyRefines_of_subset hsub) T).trans h₂
        · by_cases hTop₂ : (⊤ : Finpartition s) ∈ R₂
          · refine ⟨k₁, fun {F} _ {X} _ T h₁ _ => ?_⟩
            have hsub : R₁ ⊆ familyInf R₁ R₂ := fun P hP =>
              mem_familyInf.mpr ⟨P, hP, ⊤, hTop₂, inf_top_eq P⟩
            exact (refinements_do_not_decrease_rank hsne hR₁
              (familyRefines_of_subset hsub) T).trans h₁
          · have hinner :
                ∀ (m : ℕ) (R₁ R₂ : Finset (Finpartition s))
                  (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty),
                  (⊤ : Finpartition s) ∉ R₁ → (⊤ : Finpartition s) ∉ R₂ →
                  jMaxIndex s (jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left) hsne) = m →
                  ∀ (k₁ k₂ : ℕ),
                    ∃ C : ℕ, ∀ {F : Type u} [Field F] {X : ι → Type v} [∀ j, Finite (X j)]
                      (T : Tensor X F s),
                      rRank R₁ T ≤ k₁ → rRank R₂ T ≤ k₂ → rRank (familyInf R₁ R₂) T ≤ C := by
              intro m
              induction m using Nat.strong_induction_on with
              | ind m ih_m =>
                intro R₁ R₂ hR₁ hR₂ hTop₁ hTop₂ hm k₁ k₂
                by_cases hRtr : R₁ ∪ R₂ = R_tr s
                · rcases eq_R_tr_of_union_eq_R_tr hR₁ hR₂ hRtr with ⟨rfl, rfl⟩
                  refine ⟨k₁, fun {F} _ {X} _ T h₁ _ => ?_⟩
                  rwa [familyInf_R_tr]
                · have hU : (R₁ ∪ R₂).Nonempty := hR₁.mono Finset.subset_union_left
                  let J : Finset ι := jMax (R₁ ∪ R₂) hU hsne
                  have hJ : J ⊆ s := jMax_subset hU hsne
                  have hJ2 : 2 ≤ J.card := jMax_card_ge_two_of_ne_R_tr hU hsne hRtr
                  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
                  have hTopU : (⊤ : Finpartition s) ∉ R₁ ∪ R₂ := by
                    intro hmem
                    rcases Finset.mem_union.mp hmem with h1 | h2
                    · exact hTop₁ h1
                    · exact hTop₂ h2
                  have hJlt : J.card < s.card := jMax_card_lt_of_top_notMem hsne hU hTopU
                  have hsJ_card : (s \ J).card = s.card - J.card :=
                    Finset.card_sdiff_of_subset hJ
                  have hsJ_pos : 1 ≤ (s \ J).card := by omega
                  have hsJ_ne : (s \ J).Nonempty := Finset.card_pos.mp (by omega)
                  have hsJ_lt : (s \ J).card < d := by omega
                  have hCsub_exists :
                      ∃ Csub : ℕ → ℕ → ℕ,
                        (R_comp R₁ J).Nonempty → (R_comp R₂ J).Nonempty →
                        ∀ (a b : ℕ) {F : Type u} [Field F] {X : ι → Type v} [∀ j, Finite (X j)]
                          (D : Tensor X F (s \ J)),
                          HasRRankLe (R_comp R₁ J) a D → HasRRankLe (R_comp R₂ J) b D →
                          HasRRankLe (familyInf (R_comp R₁ J) (R_comp R₂ J)) (Csub a b) D := by
                    by_cases hcomp : (R_comp R₁ J).Nonempty ∧ (R_comp R₂ J).Nonempty
                    · have hsub : ∀ a b : ℕ, ∃ c : ℕ,
                          ∀ {F : Type u} [Field F] {X : ι → Type v} [∀ j, Finite (X j)]
                            (D : Tensor X F (s \ J)),
                            rRank (R_comp R₁ J) D ≤ a → rRank (R_comp R₂ J) D ≤ b →
                            rRank (familyInf (R_comp R₁ J) (R_comp R₂ J)) D ≤ c :=
                        fun a b => ih_d (s \ J).card hsJ_lt hsJ_pos (s \ J) rfl
                          (R_comp R₁ J) (R_comp R₂ J) hcomp.1 hcomp.2 a b
                      choose Csub hCsub using hsub
                      refine ⟨Csub, fun _ _ a b {F} _ {X} _ D hD₁ hD₂ => ?_⟩
                      have h1 : rRank (R_comp R₁ J) D ≤ a := rRank_le_of_hasRRankLe hD₁
                      have h2 : rRank (R_comp R₂ J) D ≤ b := rRank_le_of_hasRRankLe hD₂
                      exact (rRank_le_iff hsJ_ne (familyInf_nonempty hcomp.1 hcomp.2)).mp
                        (hCsub a b D h1 h2)
                    · refine ⟨fun _ _ => 0, fun h1 h2 => False.elim (hcomp ⟨h1, h2⟩)⟩
                  rcases hCsub_exists with ⟨Csub, hCsub⟩
                  let tMax : ℕ := tBound Csub k₁ k₂ (k₁ + k₂)
                  let R₁' : Finset (Finpartition s) := R_prime R₁ J hJ
                  let R₂' : Finset (Finpartition s) := R_prime R₂ J hJ
                  have hR₁' : R₁'.Nonempty := R_prime_nonempty hJ hJ2 hR₁
                  have hR₂' : R₂'.Nonempty := R_prime_nonempty hJ hJ2 hR₂
                  have hTop₁' : (⊤ : Finpartition s) ∉ R₁' :=
                    top_notMem_of_familyRefines (familyRefines_R_prime hJ R₁) hTop₁
                  have hTop₂' : (⊤ : Finpartition s) ∉ R₂' :=
                    top_notMem_of_familyRefines (familyRefines_R_prime hJ R₂) hTop₂
                  have hlt_key :
                      subsetKey (jMax (R₁' ∪ R₂') (hR₁'.mono Finset.subset_union_left) hsne) <
                        subsetKey J :=
                    jMax_R_prime_union_lt hR₁ hsne rfl hJ hJ2
                  have hm_lt :
                      jMaxIndex s (jMax (R₁' ∪ R₂') (hR₁'.mono Finset.subset_union_left) hsne) <
                        m := by
                    rw [← hm]
                    exact jMaxIndex_lt_of_subsetKey_lt hJ hJ2 hJlt hlt_key
                  let K₁ : ℕ := (k₁ + tMax) * ((k₁ + tMax + k₂) ^ 2 + 1)
                  let K₂ : ℕ := k₂ * ((k₁ + tMax + k₂) ^ 2 + 1)
                  rcases ih_m _ hm_lt R₁' R₂' hR₁' hR₂' hTop₁' hTop₂' rfl K₁ K₂ with ⟨C', hC'⟩
                  refine ⟨C' + tMax, fun {F} _ {X} _ T hT₁ hT₂ => ?_⟩
                  rcases exists_split_decomp hJ ((rRank_le_iff hsne hR₁).mp hT₁) with
                    ⟨r₁, s₁, A₁, B₁, F₁, hk₁, _, hA₁, hF₁, hDecomp₁⟩
                  rcases exists_split_decomp hJ ((rRank_le_iff hsne hR₂).mp hT₂) with
                    ⟨r₂, s₂, A₂, B₂, F₂, hk₂, _, hA₂, hF₂, hDecomp₂⟩
                  rcases inner_induction_reduction hJ hsJ_ne Csub
                      (fun h1 h2 a b D => hCsub h1 h2 a b D)
                      (by omega : r₁ ≤ k₁) (by omega : r₂ ≤ k₂)
                      A₁ B₁ A₂ B₂ hA₁ hA₂ with
                    ⟨p₁, p₂, t, A₁', B₁', A₂', B₂', A, B₁A, B₂A,
                      hp₁, hp₂, ht_le, hA₁', hA₂', hA, hIndep, hEq₁, hEq₂⟩
                  let S : Tensor X F s := ∑ i : Fin t, mulSplit hJ (A i) (B₂A i)
                  let T' : Tensor X F s := T - S
                  let A₁'' : Fin (p₁ + t) → Tensor X F (s \ J) := Fin.append A₁' A
                  let B₁'' : Fin (p₁ + t) → Tensor X F J :=
                    Fin.append B₁' (fun i => B₁A i - B₂A i)
                  have hT'₁ : T' = (∑ i, mulSplit hJ (A₁'' i) (B₁'' i)) + ∑ i, F₁ i := by
                    funext x
                    have hsum_add :
                        (∑ i : Fin (p₁ + t), mulSplit hJ (A₁'' i) (B₁'' i) x) =
                        (∑ i : Fin p₁, mulSplit hJ (A₁' i) (B₁' i) x) +
                        (∑ i : Fin t, mulSplit hJ (A i) (B₁A i) x) -
                        (∑ i : Fin t, mulSplit hJ (A i) (B₂A i) x) := by
                      rw [Fin.sum_univ_add]
                      have hleft : (∑ i : Fin p₁,
                          mulSplit hJ (A₁'' (Fin.castAdd t i)) (B₁'' (Fin.castAdd t i)) x) =
                          ∑ i : Fin p₁, mulSplit hJ (A₁' i) (B₁' i) x := by
                        refine Finset.sum_congr rfl fun i _ => ?_
                        simp [A₁'', B₁'', Fin.append_left]
                      have hright : (∑ i : Fin t,
                          mulSplit hJ (A₁'' (Fin.natAdd p₁ i)) (B₁'' (Fin.natAdd p₁ i)) x) =
                          (∑ i : Fin t, mulSplit hJ (A i) (B₁A i) x) -
                          ∑ i : Fin t, mulSplit hJ (A i) (B₂A i) x := by
                        rw [← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        simp only [A₁'', B₁'', Fin.append_right, mulSplit_apply, Pi.sub_apply]
                        ring
                      rw [hleft, hright]
                      ring
                    have hTval : T x = (∑ i : Fin p₁, mulSplit hJ (A₁' i) (B₁' i) x) +
                        (∑ i : Fin t, mulSplit hJ (A i) (B₁A i) x) + ∑ i : Fin s₁, F₁ i x := by
                      have h1 := congrFun hDecomp₁ x
                      have h2 := congrFun hEq₁ x
                      simp only [Pi.add_apply, Finset.sum_apply] at h1 h2
                      rw [h1, h2]
                    change T x - S x = _
                    simp only [S, Pi.add_apply, Finset.sum_apply]
                    rw [hTval, hsum_add]
                    ring
                  have hT'₂ : T' = (∑ i, mulSplit hJ (A₂' i) (B₂' i)) + ∑ i, F₂ i := by
                    funext x
                    have h1 := congrFun hDecomp₂ x
                    have h2 := congrFun hEq₂ x
                    change T x - S x = _
                    simp only [S, Pi.add_apply, Finset.sum_apply] at h1 h2 ⊢
                    rw [h1, h2]
                    ring
                  have hA₁'' : ∀ i, HasRRankOne (R_comp R₁ J) (A₁'' i) := by
                    intro i
                    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
                    · simpa [A₁'', Fin.append_left] using hA₁' j
                    · simpa [A₁'', Fin.append_right] using
                        hasRRankOne_mono (familyInf_refines_left _ _) (hA j)
                  have hRank₁' : rRank R₁' T' ≤ K₁ :=
                    fragmentation_rank_bound hs2 hR₁ rfl hJ
                      A₁'' B₁'' F₁ A₂' B₂' F₂ T' hT'₁ hT'₂ hIndep hA₁'' hF₁ hF₂
                      (by omega : p₁ + t + s₁ ≤ k₁ + tMax) (by omega : p₂ + s₂ ≤ k₂)
                  have hJeq₂ : J = jMax (R₂ ∪ R₁) (hR₂.mono Finset.subset_union_left) hsne :=
                    jMax_congr hsne hU (hR₂.mono Finset.subset_union_left) (Finset.union_comm R₁ R₂)
                  have hRank₂' : rRank R₂' T' ≤ K₂ := by
                    have hbound := fragmentation_rank_bound hs2 hR₂ hJeq₂ hJ
                      A₂' B₂' F₂ A₁'' B₁'' F₁ T' hT'₂ hT'₁
                      (linearIndependent_append_comm hIndep) hA₂' hF₂ hF₁
                      (by omega : p₂ + s₂ ≤ k₂) (by omega : p₁ + t + s₁ ≤ k₁ + tMax)
                    have hKeq : k₂ * ((k₂ + (k₁ + tMax)) ^ 2 + 1) = K₂ := by
                      dsimp only [K₂]; ring
                    rwa [hKeq] at hbound
                  have hT'_inf' : rRank (familyInf R₁' R₂') T' ≤ C' := hC' T' hRank₁' hRank₂'
                  have hT'_inf : rRank (familyInf R₁ R₂) T' ≤ C' :=
                    (refinements_do_not_decrease_rank hsne (familyInf_nonempty hR₁' hR₂')
                      (familyInf_mono (familyRefines_R_prime hJ R₁) (familyRefines_R_prime hJ R₂))
                      T').trans hT'_inf'
                  have hS_inf : rRank (familyInf R₁ R₂) S ≤ tMax := by
                    have hS_le : HasRRankLe (familyInf R₁ R₂) t S :=
                      (hasRRankLe_def _ _ _).mpr
                        ⟨fun i => mulSplit hJ (A i) (B₂A i),
                          fun i => hasRRankOne_familyInf_of_mulSplit hJ hJne (B₂A i) (hA i), rfl⟩
                    exact (rRank_le_of_hasRRankLe hS_le).trans ht_le
                  have hT_eq : T = T' + S := by
                    funext x; simp [T']
                  rw [hT_eq]
                  exact (rRank_add_le hsne (familyInf_nonempty hR₁ hR₂) T' S).trans
                    (Nat.add_le_add hT'_inf hS_inf)
            exact hinner _ R₁ R₂ hR₁ hR₂ hTop₁ hTop₂ rfl k₁ k₂
  exact hmain s.card (Finset.card_pos.mpr hs) s rfl R₁ R₂ hR₁ hR₂ k₁ k₂

/-- Boundedness for two partition ranks: for any `d ≥ 2`, nonempty partition families `R₁, R₂` of
`Fin d`, and integers `k₁, k₂ : ℕ`, there exists `C : ℕ` (uniform over all fields `F : Type u` and
all dimension tuples `n : Fin d → ℕ`) such that every order-`d` tensor `T` with `rRank R₁ T ≤ k₁`
and `rRank R₂ T ≤ k₂` satisfies `rRank (familyInf R₁ R₂) T ≤ C`. -/
theorem boundedness_for_two_ranks {d : ℕ} (hd : 2 ≤ d)
    (R₁ R₂ : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty) (k₁ k₂ : ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : Tensor (fun j : Fin d => Fin (n j)) F Finset.univ),
      rRank R₁ T ≤ k₁ → rRank R₂ T ≤ k₂ → rRank (familyInf R₁ R₂) T ≤ C := by
  have hs : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases boundedness_for_two_ranks_subset (ι := Fin d) hs R₁ R₂ hR₁ hR₂ k₁ k₂ with ⟨C, hC⟩
  exact ⟨C, fun {F} _ {n} T h₁ h₂ =>
    hC (F := F) (X := fun j : Fin d => Fin (n j)) T h₁ h₂⟩

end

end OuterInduction

end Papers.arxiv_2310_11356
