module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.ProperEmbedding
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman
public import Papers.arxiv_2311_09399.LinearReductions

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity

/-!
# Freiman Reductions and Centered Generalized Arithmetic Progressions

Formalization of Section 3.1 (`subsec:Freiman`: Lemmas 3.2 and 3.3) and Lemma 3.5
(`lem:shift-in-centred-GAP`) of Krachun and Petrov (`arXiv:2311.09399v1`), including
counterexamples showing the necessity of the torsion-free and injectivity hypotheses in
Lemmas 3.2 and 3.5, together with their sharp repaired forms. All results are proved under
standard Lean axioms.

## Main declarations

* `lemma_freiman_false_without_torsionFree`: Counterexample showing that the
  torsion-unrestricted statement of Freiman's theorem fails even at doubling constant `1`.
* `lemma_freiman_torsionFree`: Sharp repaired Freiman theorem for torsion-free abelian groups.
* `lemma_freiman_strong`: Iterated dimension-drop strengthening yielding a `k`-proper
  generalized arithmetic progression for an arbitrary parameter function `γ`.
* `card_union_image_add_le`: Doubling bound `#((A ∪ T A) + (A ∪ T A)) ≤ (2 K^2 + K) * #(A ∪ T A)`
  for an injective additive endomorphism `T`.
* `lemma_shift_in_centered_GAP_false_of_zero`: Counterexample showing that the
  shift-into-centered-GAP lemma fails without injectivity of `T` (at `d = 1`, `T = 0`, `K = 1`).
* `lemma_shift_in_centered_GAP`: Sharp repaired shift-into-centered-GAP lemma assuming
  injectivity of the integer endomorphism `T_ℤ`.

## Source correspondence

`arXiv:2311.09399v1`: Section 3.1 (`subsec:Freiman`), Lemma 3.2 (`lem:Freiman`, ll. 437–440),
Lemma 3.3 (`lem:Freiman-strong`, ll. 444–470), and Section 3.2, Lemma 3.5
(`lem:shift-in-centred-GAP`, ll. 538–545).
-/

public section

namespace Papers.arxiv_2311_09399

open Finset AddCommGroup
open scoped Pointwise

universe u

/-! ### 1. Freiman's Theorem: Counterexample and Torsion-Free Repair -/

section FreimanBasic

/-- **Counterexample for torsion-unrestricted Freiman embedding**: without `[IsAddTorsionFree G]`,
Freiman's proper GAP embedding fails even at doubling constant `K = 1`, as witnessed in every
universe by `ULift (Fin (d + 1) → ZMod 2)`. -/
theorem lemma_freiman_false_without_torsionFree :
    ¬ ∃ (d : ℕ) (F : ℝ), 0 < F ∧
      ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
        {A : Finset G}, A.Nonempty → (#(A + A) : ℝ) ≤ 1 * #A →
        ∃ P : GeneralizedProgression G,
          P.dim ≤ d ∧ P.IsProper ∧ A ⊆ P.toFinset ∧ (#P.toFinset : ℝ) ≤ F * #A :=
  AddCommGroup.not_exists_freiman_without_torsionFree

/-- **Sharp repair of Freiman's theorem for torsion-free abelian groups**: for every `K : ℝ`,
there exist `d : ℕ` and `F > 0` such that every nonempty finite subset `A` of any torsion-free
abelian group `G : Type u` with `#(A + A) ≤ K * #A` is contained in a proper generalized
arithmetic progression `P` with `P.dim ≤ d` and `#P.toFinset ≤ F * #A`. -/
theorem lemma_freiman_torsionFree (K : ℝ) :
    ∃ (d : ℕ) (F : ℝ), 0 < F ∧
      ∀ {G : Type u} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
        {A : Finset G}, A.Nonempty → (#(A + A) : ℝ) ≤ K * #A →
        ∃ P : GeneralizedProgression G,
          P.dim ≤ d ∧ P.IsProper ∧ A ⊆ P.toFinset ∧ (#P.toFinset : ℝ) ≤ F * #A :=
  AddCommGroup.exists_proper_generalizedProgression_of_doubling K

end FreimanBasic

/-! ### 2. Strong `k`-Proper Freiman Embedding via Iterated Dimension Drop -/

section FreimanStrong

/-- Monotone rectangular envelope of `γ : ℕ → ℕ → ℕ` over `{0, …, M} × {0, …, D}`. -/
private def γMax (γ : ℕ → ℕ → ℕ) (M D : ℕ) : ℕ :=
  ((Finset.range (M + 1)) ×ˢ (Finset.range (D + 1))).sup fun p ↦ γ p.1 p.2

private lemma le_γMax (γ : ℕ → ℕ → ℕ) {m M d D : ℕ} (hm : m ≤ M) (hd : d ≤ D) :
    γ m d ≤ γMax γ M D := by
  refine Finset.le_sup (f := fun p : ℕ × ℕ ↦ γ p.1 p.2) (b := (m, d)) ?_
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private lemma γMax_mono (γ : ℕ → ℕ → ℕ) {M₁ M₂ D₁ D₂ : ℕ} (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) :
    γMax γ M₁ D₁ ≤ γMax γ M₂ D₂ := by
  refine Finset.sup_mono (Finset.product_subset_product ?_ ?_)
  · exact Finset.range_mono (by omega)
  · exact Finset.range_mono (by omega)

private lemma generalizedProgression_dilate_volume_le {G : Type*}
    (P : GeneralizedProgression G) (k : ℕ) :
    (P.dilate k).volume ≤ (max 1 k) ^ P.dim * P.volume := by
  rw [GeneralizedProgression.volume_def, GeneralizedProgression.volume_def]
  calc
    ∏ j : Fin (P.dilate k).dim, ((P.dilate k).length j + 1)
      = ∏ j : Fin P.dim, (k * P.length j + 1) := rfl
    _ ≤ ∏ j : Fin P.dim, (max 1 k) * (P.length j + 1) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · rw [max_eq_right hk, Nat.mul_add, Nat.mul_one]
            exact Nat.add_le_add_left hk _
    _ = (max 1 k) ^ P.dim * ∏ j : Fin P.dim, (P.length j + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma generalizedProgression_isProper_of_dim_zero {G : Type*} [AddCommMonoid G]
    {P : GeneralizedProgression G} (hdim : P.dim = 0) : P.IsProper := by
  rw [GeneralizedProgression.isProper_def]
  intro ℓ₁ _ ℓ₂ _ _
  ext j
  exact (hdim ▸ j).elim0

/-- Iterated dimension-drop induction: given any proper GAP of dimension at most `r` covering `A`
with size at most `M₀ * #A`, we can pass to a proper GAP of dimension at most `P.dim` covering `A`
that is `γ (#Q.toFinset / #A) Q.dim`-proper with size bounded solely in terms of `γ`, `r`, `M₀`. -/
private lemma exists_kProper_of_proper_dim_le (γ : ℕ → ℕ → ℕ) :
    ∀ (r : ℕ) (M₀ : ℝ), 0 < M₀ →
      ∃ M : ℝ, 0 < M ∧
        ∀ {G : Type u} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
          {A : Finset G} (P : GeneralizedProgression G),
          A.Nonempty → P.dim ≤ r → P.IsProper → A ⊆ P.toFinset →
          (#P.toFinset : ℝ) ≤ M₀ * #A →
          ∃ Q : GeneralizedProgression G,
            Q.dim ≤ P.dim ∧ Q.IsProper ∧ A ⊆ Q.toFinset ∧
            (#Q.toFinset : ℝ) ≤ M * #A ∧ Q.IsKProper (γ (#Q.toFinset / #A) Q.dim) := by
  intro r
  induction r with
  | zero =>
    intro M₀ hM₀
    refine ⟨M₀, hM₀, fun P _ hdim hprop hsub hcard ↦ ⟨P, le_rfl, hprop, hsub, hcard, ?_⟩⟩
    rw [GeneralizedProgression.isKProper_def]
    exact generalizedProgression_isProper_of_dim_zero (Nat.eq_zero_of_le_zero hdim)
  | succ r ih =>
    intro M₀ hM₀
    let Kmax : ℕ := max 1 (γMax γ (Nat.floor M₀) (r + 1))
    have hKmax_pos : 1 ≤ Kmax := le_max_left _ _
    let C : ℕ := GeneralizedProgression.properCompressionBound (r + 1) * Kmax ^ (r + 1)
    have hC_pos : 0 < (C : ℝ) := by
      have h1 : 1 ≤ GeneralizedProgression.properCompressionBound (r + 1) :=
        GeneralizedProgression.one_le_properCompressionBound (r + 1)
      have h2 : 1 ≤ Kmax ^ (r + 1) := one_le_pow₀ hKmax_pos
      exact_mod_cast Nat.mul_pos h1 h2
    let M₁ : ℝ := (C : ℝ) * M₀
    have hM₁ : 0 < M₁ := mul_pos hC_pos hM₀
    obtain ⟨M₂, hM₂, hih⟩ := ih M₁ hM₁
    refine ⟨max M₀ M₂, lt_of_lt_of_le hM₀ (le_max_left _ _), ?_⟩
    intro G _ _ _ A P hA hdim hprop hsub hcard
    set k : ℕ := γ (#P.toFinset / #A) P.dim
    by_cases hkprop : P.IsKProper k
    · refine ⟨P, le_rfl, hprop, hsub, ?_, hkprop⟩
      exact hcard.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        exact hkprop (hk_eq ▸ P.isKProper_zero)
      have hdiv_le : #P.toFinset / #A ≤ Nat.floor M₀ := by
        apply Nat.le_floor
        have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
        have hmul_nat : (#P.toFinset / #A) * #A ≤ #P.toFinset := Nat.div_mul_le_self _ _
        have hmul_real : ((#P.toFinset / #A : ℕ) : ℝ) * (#A : ℝ) ≤ M₀ * (#A : ℝ) :=
          (by exact_mod_cast hmul_nat : ((#P.toFinset / #A : ℕ) : ℝ) * (#A : ℝ) ≤
            (#P.toFinset : ℝ)).trans hcard
        exact le_of_mul_le_mul_right hmul_real hA_pos
      have hk_le : k ≤ Kmax :=
        (le_γMax γ hdiv_le hdim).trans (le_max_right _ _)
      have hnot_dil : ¬ (P.dilate k).IsProper := by
        rwa [← GeneralizedProgression.isKProper_def]
      obtain ⟨P₁, hsub₁, _, hprop₁, _, hdim₁_lt, hvol₁⟩ :=
        GeneralizedProgression.exists_isProper_subset_le_dim (P.dilate k)
      have hP₁_dim_lt : P₁.dim < P.dim := by
        simpa [GeneralizedProgression.dilate_dim] using hdim₁_lt hnot_dil
      have hP₁_dim_le : P₁.dim ≤ r := by omega
      have hA_sub₁ : A ⊆ P₁.toFinset := by
        have hP_sub : P.toFinset ⊆ (P.dilate k).toFinset := by
          simpa [GeneralizedProgression.dilate_one] using P.toFinset_dilate_mono hk_pos
        exact hsub.trans (hP_sub.trans hsub₁)
      have hP₁_card_nat : #P₁.toFinset ≤ C * #P.toFinset := by
        have hbound_mono : GeneralizedProgression.properCompressionBound (P.dilate k).dim ≤
            GeneralizedProgression.properCompressionBound (r + 1) :=
          GeneralizedProgression.properCompressionBound_mono (by
            simpa [GeneralizedProgression.dilate_dim] using hdim)
        have hpow_le : (max 1 k) ^ P.dim ≤ Kmax ^ (r + 1) := by
          have hmax_le : max 1 k ≤ Kmax := max_le hKmax_pos hk_le
          exact (Nat.pow_le_pow_left hmax_le P.dim).trans
            (Nat.pow_le_pow_right hKmax_pos hdim)
        calc
          #P₁.toFinset ≤ P₁.volume := P₁.card_toFinset_le_volume
          _ ≤ GeneralizedProgression.properCompressionBound (P.dilate k).dim *
                (P.dilate k).volume := hvol₁
          _ ≤ GeneralizedProgression.properCompressionBound (r + 1) *
                ((max 1 k) ^ P.dim * P.volume) :=
              Nat.mul_le_mul hbound_mono (generalizedProgression_dilate_volume_le P k)
          _ ≤ GeneralizedProgression.properCompressionBound (r + 1) *
                (Kmax ^ (r + 1) * P.volume) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
          _ = C * P.volume := by simp only [C, mul_assoc]
          _ = C * #P.toFinset := by rw [hprop.card_toFinset_eq_volume]
      have hP₁_card : (#P₁.toFinset : ℝ) ≤ M₁ * #A := by
        calc
          (#P₁.toFinset : ℝ) ≤ (C : ℝ) * (#P.toFinset : ℝ) := by exact_mod_cast hP₁_card_nat
          _ ≤ (C : ℝ) * (M₀ * (#A : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard hC_pos.le
          _ = M₁ * (#A : ℝ) := by simp only [M₁, mul_assoc]
      obtain ⟨Q, hQdim, hQprop, hQsub, hQcard, hQkprop⟩ :=
        hih P₁ hA hP₁_dim_le hprop₁ hA_sub₁ hP₁_card
      exact ⟨Q, hQdim.trans hP₁_dim_lt.le, hQprop, hQsub,
        hQcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)),
        hQkprop⟩

/-- **Strong `k`-proper Freiman theorem**: for every `K : ℝ`, there exists `d : ℕ` (depending only
on `K`) such that for any parameter function `γ : ℕ → ℕ → ℕ`, there exists `F > 0` such that
every nonempty finite subset `A` of any torsion-free abelian group `G : Type u` with
`#(A + A) ≤ K * #A` is contained in a proper generalized arithmetic progression `P` with
`P.dim ≤ d`, `#P.toFinset ≤ F * #A`, and `P.IsKProper (γ (#P.toFinset / #A) P.dim)`. -/
theorem lemma_freiman_strong (K : ℝ) :
    ∃ d : ℕ, ∀ (γ : ℕ → ℕ → ℕ), ∃ F : ℝ, 0 < F ∧
      ∀ {G : Type u} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
        {A : Finset G}, A.Nonempty → (#(A + A) : ℝ) ≤ K * #A →
        ∃ P : GeneralizedProgression G,
          P.dim ≤ d ∧ P.IsProper ∧ A ⊆ P.toFinset ∧
          (#P.toFinset : ℝ) ≤ F * #A ∧ P.IsKProper (γ (#P.toFinset / #A) P.dim) := by
  obtain ⟨d, M₀, hM₀, hfreiman⟩ := lemma_freiman_torsionFree.{u} K
  refine ⟨d, fun γ ↦ ?_⟩
  obtain ⟨F, hF, hdrop⟩ := exists_kProper_of_proper_dim_le.{u} γ d M₀ hM₀
  refine ⟨F, hF, fun hA hdoub ↦ ?_⟩
  obtain ⟨P₀, hP₀dim, hP₀prop, hP₀sub, hP₀card⟩ := hfreiman hA hdoub
  obtain ⟨Q, hQdim, hQprop, hQsub, hQcard, hQkprop⟩ :=
    hdrop P₀ hA hP₀dim hP₀prop hP₀sub hP₀card
  exact ⟨Q, hQdim.trans hP₀dim, hQprop, hQsub, hQcard, hQkprop⟩

end FreimanStrong

/-! ### 3. Plünnecke–Ruzsa Doubling Bound for `A ∪ T A` -/

section UnionDoubling

/-- **Plünnecke–Ruzsa doubling bound for `A ∪ T A`**: if `T : G →+ G` is an injective additive
endomorphism and `#(Finset.sumDilate T A) ≤ K * #A` for nonempty `A`, then `B := A ∪ A.image T`
satisfies `#(B + B) ≤ (2 * K^2 + K) * #B`. -/
theorem card_union_image_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : G →+ G) (hT : Function.Injective T) {A : Finset G} (hA : A.Nonempty)
    {K : ℝ} (hK : ((Finset.sumDilate T A).card : ℝ) ≤ K * #A) :
    (#((A ∪ A.image T) + (A ∪ A.image T)) : ℝ) ≤ (2 * K ^ 2 + K) * #(A ∪ A.image T) := by
  set S : Finset G := A.image T
  have hS_card : #S = #A := Finset.card_image_of_injective A hT
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hAS_eq : Finset.sumDilate T A = A + S := Finset.sumDilate_eq_add_image T A
  have hAS_le : (#(A + S) : ℝ) ≤ K * (#A : ℝ) := hAS_eq ▸ hK
  have hK_nonneg : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * (#A : ℝ) := (Nat.cast_nonneg _).trans hAS_le
    exact nonneg_of_mul_nonneg_left h0 hA_pos
  have hSS_le : (#(S + S) : ℝ) ≤ K ^ 2 * (#A : ℝ) := by
    have htri : (#(S + S) : ℝ) * (#A : ℝ) ≤ (#(S + A) : ℝ) * (#(A + S) : ℝ) := by
      exact_mod_cast Finset.ruzsa_triangle_inequality_add_add_add S A S
    have hmul : (#(S + S) : ℝ) * (#A : ℝ) ≤ (K ^ 2 * (#A : ℝ)) * (#A : ℝ) := by
      calc
        (#(S + S) : ℝ) * (#A : ℝ) ≤ (#(S + A) : ℝ) * (#(A + S) : ℝ) := htri
        _ = (#(A + S) : ℝ) * (#(A + S) : ℝ) := by rw [add_comm S A]
        _ ≤ (K * (#A : ℝ)) * (K * (#A : ℝ)) :=
            mul_le_mul hAS_le hAS_le (Nat.cast_nonneg _) (mul_nonneg hK_nonneg hA_pos.le)
        _ = (K ^ 2 * (#A : ℝ)) * (#A : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hA_pos
  have hAA_le : (#(A + A) : ℝ) ≤ K ^ 2 * (#A : ℝ) := by
    have htri : (#(A + A) : ℝ) * (#S : ℝ) ≤ (#(A + S) : ℝ) * (#(S + A) : ℝ) := by
      exact_mod_cast Finset.ruzsa_triangle_inequality_add_add_add A S A
    rw [hS_card] at htri
    have hmul : (#(A + A) : ℝ) * (#A : ℝ) ≤ (K ^ 2 * (#A : ℝ)) * (#A : ℝ) := by
      calc
        (#(A + A) : ℝ) * (#A : ℝ) ≤ (#(A + S) : ℝ) * (#(S + A) : ℝ) := htri
        _ = (#(A + S) : ℝ) * (#(A + S) : ℝ) := by rw [add_comm S A]
        _ ≤ (K * (#A : ℝ)) * (K * (#A : ℝ)) :=
            mul_le_mul hAS_le hAS_le (Nat.cast_nonneg _) (mul_nonneg hK_nonneg hA_pos.le)
        _ = (K ^ 2 * (#A : ℝ)) * (#A : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hA_pos
  have hsub : (A ∪ S) + (A ∪ S) ⊆ (A + A) ∪ (A + S) ∪ (S + S) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rcases Finset.mem_union.mp hx with hxA | hxS <;>
      rcases Finset.mem_union.mp hy with hyA | hyS
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.add_mem_add hxA hyA))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.add_mem_add hxA hyS))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (by rw [add_comm x y]; exact Finset.add_mem_add hyA hxS))
    · exact Finset.mem_union_right _ (Finset.add_mem_add hxS hyS)
  have hcard_nat : #((A ∪ S) + (A ∪ S)) ≤ #(A + A) + #(A + S) + #(S + S) := by
    calc
      #((A ∪ S) + (A ∪ S)) ≤ #((A + A) ∪ (A + S) ∪ (S + S)) := Finset.card_le_card hsub
      _ ≤ #((A + A) ∪ (A + S)) + #(S + S) := Finset.card_union_le _ _
      _ ≤ #(A + A) + #(A + S) + #(S + S) := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hA_le_B : (#A : ℝ) ≤ (#(A ∪ S) : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_left
  calc
    (#((A ∪ S) + (A ∪ S)) : ℝ)
      ≤ (#(A + A) : ℝ) + (#(A + S) : ℝ) + (#(S + S) : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ K ^ 2 * (#A : ℝ) + K * (#A : ℝ) + K ^ 2 * (#A : ℝ) :=
        add_le_add (add_le_add hAA_le hAS_le) hSS_le
    _ = (2 * K ^ 2 + K) * (#A : ℝ) := by ring
    _ ≤ (2 * K ^ 2 + K) * (#(A ∪ S) : ℝ) :=
        mul_le_mul_of_nonneg_left hA_le_B (by positivity)

end UnionDoubling

/-! ### 4. Shift into a Centered GAP: Counterexample and Injective Repair -/

section ShiftInCenteredGAP

private lemma centeredProgression_dilate_two_volume_le {G : Type*}
    (P : CenteredProgression G) : (P.dilate 2).volume ≤ 2 ^ P.dim * P.volume := by
  rw [CenteredProgression.volume_def, CenteredProgression.volume_def]
  calc
    ∏ j : Fin (P.dilate 2).dim, (2 * (P.dilate 2).length j + 1)
      = ∏ j : Fin P.dim, (2 * (2 * P.length j) + 1) := rfl
    _ ≤ ∏ j : Fin P.dim, 2 * (2 * P.length j + 1) :=
          Finset.prod_le_prod fun _ _ ↦ by omega
    _ = 2 ^ P.dim * ∏ j : Fin P.dim, (2 * P.length j + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma two_pow_sub_eq_iff {i₁ j₁ i₂ j₂ : ℕ} (h₁ : j₁ < i₁) (h₂ : j₂ < i₂)
    (heq : (2 : ℤ) ^ i₁ - (2 : ℤ) ^ j₁ = (2 : ℤ) ^ i₂ - (2 : ℤ) ^ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hnat : 2 ^ i₁ + 2 ^ j₂ = 2 ^ i₂ + 2 ^ j₁ := by
    have hz : ((2 ^ i₁ + 2 ^ j₂ : ℕ) : ℤ) = ((2 ^ i₂ + 2 ^ j₁ : ℕ) : ℤ) := by
      push_cast; linarith
    exact Int.ofNat.inj hz
  have hj_not_lt : ∀ {a b c d : ℕ}, b < a → d < c →
      2 ^ a + 2 ^ d = 2 ^ c + 2 ^ b → ¬ b < d := by
    intro a b c d hab hcd hsum hbd
    have hdvd : 2 ^ (b + 1) ∣ 2 ^ a + 2 ^ d :=
      dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
    have hdvd_c : 2 ^ (b + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
    rw [hsum] at hdvd
    have hdvd_b : 2 ^ (b + 1) ∣ 2 ^ b := (Nat.dvd_add_right hdvd_c).mp hdvd
    have hle : 2 ^ (b + 1) ≤ 2 ^ b := Nat.le_of_dvd (by positivity) hdvd_b
    have hlt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self b)
    omega
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd hlt (hj_not_lt h₁ h₂ hnat)
    · rfl
    · exact absurd hgt (hj_not_lt h₂ h₁ hnat.symm)
  subst hj
  have hi_pow : 2 ^ i₁ = 2 ^ i₂ := by omega
  exact ⟨Nat.pow_right_injective (by omega : 2 ≤ 2) hi_pow, rfl⟩

private lemma card_strictPairs_range (m : ℕ) :
    2 * ((Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.2 < p.1).card = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ p.2 < p.1) =
          ((Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.2 < p.1) ∪
            (Finset.range m).image (fun j ↦ (m, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hji⟩
        by_cases him : i = m
        · exact Or.inr ⟨j, by omega, him.symm, rfl⟩
        · exact Or.inl ⟨⟨by omega, by omega⟩, hji⟩
      · rintro (⟨⟨hi, hj⟩, hji⟩ | ⟨j', hj', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hji⟩
        · exact ⟨⟨by omega, by omega⟩, hj'⟩
    have hdisj : Disjoint
        ((Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.2 < p.1)
        ((Finset.range m).image (fun j ↦ (m, j))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp2
      have := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
      rw [Finset.mem_range] at this
      omega
    have himg : ((Finset.range m).image (fun j ↦ (m, j))).card = m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, himg, mul_add, ih]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **Counterexample for shift-into-centered-GAP without injectivity**: when `d = 1`, `T = 0`,
`K = 1`, and `γ ≡ 1`, the shift-into-centered-GAP claim fails, as witnessed by lacunary powers
of `2`: `#(A_m + 0 · A_m) = #A_m`, whereas `#(A_m - A_m) ≥ m (m - 1) / 2` outgrows `2^{n₀} F m`. -/
theorem lemma_shift_in_centered_GAP_false_of_zero :
    ¬ ∃ (n₀ : ℕ) (F : ℝ), 0 < F ∧
      ∀ (A : Finset (Fin 1 → ℤ)), A.Nonempty →
        ((Finset.sumDilate (0 : Module.End ℤ (Fin 1 → ℤ)) A).card : ℝ) ≤ 1 * #A →
        ∃ (x : Fin 1 → ℤ) (P : CenteredProgression (Fin 1 → ℤ)),
          P.dim ≤ n₀ ∧
          (-x) +ᵥ A ⊆ P.toFinset ∧
          ((-x) +ᵥ A).image (0 : Module.End ℤ (Fin 1 → ℤ)) ⊆ P.toFinset ∧
          (#P.toFinset : ℝ) ≤ F * #A ∧
          P.IsKProper 1 := by
  rintro ⟨n₀, F, hF, hclaim⟩
  let m : ℕ := Nat.ceil (2 * (2 : ℝ) ^ n₀ * F) + 2
  have hm_pos : 0 < m := by positivity
  let f : ℕ → (Fin 1 → ℤ) := fun j _ ↦ (2 : ℤ) ^ j
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have h0 : (2 : ℤ) ^ i = (2 : ℤ) ^ j := congrFun hij 0
    have hnat : 2 ^ i = 2 ^ j := by exact_mod_cast h0
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) hnat
  let A : Finset (Fin 1 → ℤ) := (Finset.range m).image f
  have hA_card : #A = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (hA_card ▸ hm_pos)
  have hsum_eq : Finset.sumDilate (0 : Module.End ℤ (Fin 1 → ℤ)) A = A := by
    ext z
    simp only [Finset.mem_sumDilate, LinearMap.zero_apply, add_zero]
    constructor
    · rintro ⟨a, ha, _, _, rfl⟩; exact ha
    · intro hz; obtain ⟨b, hb⟩ := hA_ne; exact ⟨z, hz, b, hb, rfl⟩
  have hsum_le : ((Finset.sumDilate (0 : Module.End ℤ (Fin 1 → ℤ)) A).card : ℝ) ≤ 1 * #A := by
    rw [hsum_eq, one_mul]
  obtain ⟨x, P, hPdim, hAsub, _, hPcard, hP1prop⟩ := hclaim A hA_ne hsum_le
  have hPprop : P.IsProper := P.isKProper_one_iff.mp hP1prop
  have hdiff_sub : A - A ⊆ (P.dilate 2).toFinset := by
    rw [← P.toFinset_sub_toFinset]
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
    have ha' : -x + a ∈ P.toFinset := hAsub (Finset.vadd_mem_vadd_finset ha)
    have hb' : -x + b ∈ P.toFinset := hAsub (Finset.vadd_mem_vadd_finset hb)
    have hsub_eq : (-x + a) - (-x + b) = a - b := by abel
    exact hsub_eq ▸ Finset.sub_mem_sub ha' hb'
  let pairs : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.2 < p.1
  let g : ℕ × ℕ → (Fin 1 → ℤ) := fun p _ ↦ (2 : ℤ) ^ p.1 - (2 : ℤ) ^ p.2
  have hg_inj : Set.InjOn g (pairs : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h0 : (2 : ℤ) ^ p.1 - (2 : ℤ) ^ p.2 = (2 : ℤ) ^ q.1 - (2 : ℤ) ^ q.2 := congrFun hpq 0
    obtain ⟨h1, h2⟩ := two_pow_sub_eq_iff hp' hq' h0
    exact Prod.ext h1 h2
  have hg_sub : pairs.image g ⊆ A - A := by
    intro z hz
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    have hi : f i ∈ A := Finset.mem_image_of_mem f hmem.1
    have hj : f j ∈ A := Finset.mem_image_of_mem f hmem.2
    have hEq : f i - f j = g (i, j) := rfl
    exact hEq ▸ Finset.sub_mem_sub hi hj
  have hdiff_lower : m * (m - 1) ≤ 2 * #(A - A) := by
    calc
      m * (m - 1) = 2 * pairs.card := (card_strictPairs_range m).symm
      _ = 2 * (pairs.image g).card := by rw [Finset.card_image_of_injOn hg_inj]
      _ ≤ 2 * #(A - A) := Nat.mul_le_mul_left 2 (Finset.card_le_card hg_sub)
  have hdiff_upper_nat : #(A - A) ≤ 2 ^ n₀ * #P.toFinset := by
    calc
      #(A - A) ≤ #(P.dilate 2).toFinset := Finset.card_le_card hdiff_sub
      _ ≤ (P.dilate 2).volume := (P.dilate 2).card_toFinset_le_volume
      _ ≤ 2 ^ P.dim * P.volume := centeredProgression_dilate_two_volume_le P
      _ ≤ 2 ^ n₀ * P.volume :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hPdim)
      _ = 2 ^ n₀ * #P.toFinset := by rw [hPprop.card_toFinset_eq_volume]
  have hreal_bound : (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (2 * (2 : ℝ) ^ n₀ * F) * (m : ℝ) := by
    calc
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ 2 * (#(A - A) : ℝ) := by exact_mod_cast hdiff_lower
      _ ≤ 2 * ((2 : ℝ) ^ n₀ * (#P.toFinset : ℝ)) := by
          have hcast : (#(A - A) : ℝ) ≤ (2 : ℝ) ^ n₀ * (#P.toFinset : ℝ) := by
            exact_mod_cast hdiff_upper_nat
          linarith
      _ ≤ 2 * ((2 : ℝ) ^ n₀ * (F * (m : ℝ))) := by
          rw [hA_card] at hPcard
          have hpow : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ n₀ := by positivity
          nlinarith
      _ = (2 * (2 : ℝ) ^ n₀ * F) * (m : ℝ) := by ring
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n₀ * F := by
    rw [mul_comm (m : ℝ)] at hreal_bound
    exact le_of_mul_le_mul_right hreal_bound hm_real_pos
  have hceil : 2 * (2 : ℝ) ^ n₀ * F ≤ (Nat.ceil (2 * (2 : ℝ) ^ n₀ * F) : ℝ) := Nat.le_ceil _
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (Nat.ceil (2 * (2 : ℝ) ^ n₀ * F) : ℝ) + 1 := by
    have : m - 1 = Nat.ceil (2 * (2 : ℝ) ^ n₀ * F) + 1 := by omega
    rw [this]; push_cast; ring
  linarith

/-- **Sharp repair of the shift-into-centered-GAP lemma**: for any injective integer endomorphism
`T_ℤ` of `Fin d → ℤ` and any `K : ℝ`, there exists `n₀ : ℕ` (depending only on `K` and `T_ℤ`) such
that for any parameter function `γ : ℕ → ℕ → ℕ`, there exists `F > 0` such that every nonempty
finite subset `A ⊂ ℤ^d` with `#(Finset.sumDilate T_ℤ A) ≤ K * #A` has a shift `x ∈ A` and a proper
centered GAP `P` of dimension `P.dim ≤ n₀` and size `#P.toFinset ≤ F * #A` containing both
`(-x) +ᵥ A` and `((-x) +ᵥ A).image T_ℤ`, which is `γ (#P.toFinset / #A) P.dim`-proper. -/
theorem lemma_shift_in_centered_GAP {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (hT : Function.Injective T_ℤ)
    (K : ℝ) :
    ∃ n₀ : ℕ, ∀ (γ : ℕ → ℕ → ℕ), ∃ F : ℝ, 0 < F ∧
      ∀ (A : Finset (Fin d → ℤ)), A.Nonempty →
        ((Finset.sumDilate T_ℤ A).card : ℝ) ≤ K * #A →
        ∃ (x : Fin d → ℤ) (P : CenteredProgression (Fin d → ℤ)),
          x ∈ A ∧
          P.dim ≤ n₀ ∧
          P.IsProper ∧
          (-x) +ᵥ A ⊆ P.toFinset ∧
          ((-x) +ᵥ A).image T_ℤ ⊆ P.toFinset ∧
          (#P.toFinset : ℝ) ≤ F * #A ∧
          P.IsKProper (γ (#P.toFinset / #A) P.dim) := by
  let K' : ℝ := 2 * K ^ 2 + K
  obtain ⟨n₀, hstrong_all⟩ := lemma_freiman_strong.{0} K'
  refine ⟨n₀, fun γ ↦ ?_⟩
  let γ' : ℕ → ℕ → ℕ := fun r n ↦ 2 * max 1 (γMax γ (2 ^ (n + 1) * (r + 1)) n)
  obtain ⟨F₀, hF₀, hstrong⟩ := hstrong_all γ'
  refine ⟨(2 : ℝ) ^ (n₀ + 1) * F₀, by positivity, fun A hA hAK ↦ ?_⟩
  let B : Finset (Fin d → ℤ) := A ∪ A.image T_ℤ
  have hB_ne : B.Nonempty := hA.mono Finset.subset_union_left
  have hB_card_le : #B ≤ 2 * #A := by
    calc
      #B ≤ #A + #(A.image T_ℤ) := Finset.card_union_le _ _
      _ ≤ #A + #A := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * #A := by ring
  have hB_doub : (#(B + B) : ℝ) ≤ K' * #B :=
    card_union_image_add_le T_ℤ.toAddMonoidHom hT hA hAK
  obtain ⟨P, hPdim, hPprop, hBsub, hPcard, hPkprop⟩ := hstrong hB_ne hB_doub
  obtain ⟨x, hxA⟩ := hA
  let P' : CenteredProgression (Fin d → ℤ) := P.diffCentered
  have hP'_dim : P'.dim = P.dim := P.diffCentered_dim
  have hP'_card_nat : #P'.toFinset ≤ 2 ^ P.dim * #P.toFinset := by
    calc
      #P'.toFinset ≤ 2 ^ P.dim * P.volume := P.card_diffCentered_toFinset_le
      _ = 2 ^ P.dim * #P.toFinset := by rw [hPprop.card_toFinset_eq_volume]
  have hP_le_div_mul : #P.toFinset ≤ (#P.toFinset / #B + 1) * #B := by
    have hmod : #P.toFinset % #B < #B := Nat.mod_lt _ hB_ne.card_pos
    have hdiv : #B * (#P.toFinset / #B) + #P.toFinset % #B = #P.toFinset := Nat.div_add_mod _ _
    nlinarith
  have hratio_le : #P'.toFinset / #A ≤ 2 ^ (P.dim + 1) * (#P.toFinset / #B + 1) := by
    apply Nat.div_le_of_le_mul
    calc
      #P'.toFinset ≤ 2 ^ P.dim * #P.toFinset := hP'_card_nat
      _ ≤ 2 ^ P.dim * ((#P.toFinset / #B + 1) * #B) := Nat.mul_le_mul_left _ hP_le_div_mul
      _ ≤ 2 ^ P.dim * ((#P.toFinset / #B + 1) * (2 * #A)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB_card_le)
      _ = #A * (2 ^ (P.dim + 1) * (#P.toFinset / #B + 1)) := by rw [pow_succ]; ring
  set k₀ : ℕ := max 1 (γMax γ (2 ^ (P.dim + 1) * (#P.toFinset / #B + 1)) P.dim)
  have hP'_k₀ : P'.IsKProper k₀ := hPkprop.diffCentered
  have hP'_prop : P'.IsProper := hP'_k₀.isProper (le_max_left _ _)
  have hγ_le_k₀ : γ (#P'.toFinset / #A) P'.dim ≤ k₀ := by
    rw [hP'_dim]
    exact (le_γMax γ hratio_le le_rfl).trans (le_max_right _ _)
  have hP'_kprop : P'.IsKProper (γ (#P'.toFinset / #A) P'.dim) := hP'_k₀.mono hγ_le_k₀
  have hshift_sub : (-x) +ᵥ A ⊆ P'.toFinset := by
    rw [show P'.toFinset = P.toFinset - P.toFinset from P.toFinset_sub_toFinset.symm]
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hz
    have haP : a ∈ P.toFinset := hBsub (Finset.mem_union_left _ ha)
    have hxP : x ∈ P.toFinset := hBsub (Finset.mem_union_left _ hxA)
    have hEq : a - x = (-x) +ᵥ a := by rw [vadd_eq_add]; abel
    exact hEq ▸ Finset.sub_mem_sub haP hxP
  have hshift_img_sub : ((-x) +ᵥ A).image T_ℤ ⊆ P'.toFinset := by
    rw [show P'.toFinset = P.toFinset - P.toFinset from P.toFinset_sub_toFinset.symm]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hy
    have hTaP : T_ℤ a ∈ P.toFinset :=
      hBsub (Finset.mem_union_right _ (Finset.mem_image_of_mem T_ℤ ha))
    have hTxP : T_ℤ x ∈ P.toFinset :=
      hBsub (Finset.mem_union_right _ (Finset.mem_image_of_mem T_ℤ hxA))
    have hEq : T_ℤ a - T_ℤ x = T_ℤ ((-x) +ᵥ a) := by
      rw [vadd_eq_add, map_add, map_neg]; abel
    exact hEq ▸ Finset.sub_mem_sub hTaP hTxP
  have hP'_card : (#P'.toFinset : ℝ) ≤ (2 : ℝ) ^ (n₀ + 1) * F₀ * (#A : ℝ) := by
    have hP'_cast : (#P'.toFinset : ℝ) ≤ (2 : ℝ) ^ P.dim * (#P.toFinset : ℝ) := by
      exact_mod_cast hP'_card_nat
    have hpow_le : (2 : ℝ) ^ P.dim ≤ (2 : ℝ) ^ n₀ :=
      pow_le_pow_right₀ (by norm_num) hPdim
    have hB_cast : (#B : ℝ) ≤ 2 * (#A : ℝ) := by exact_mod_cast hB_card_le
    calc
      (#P'.toFinset : ℝ) ≤ (2 : ℝ) ^ P.dim * (#P.toFinset : ℝ) := hP'_cast
      _ ≤ (2 : ℝ) ^ n₀ * (F₀ * (#B : ℝ)) :=
          mul_le_mul hpow_le hPcard (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ n₀ * (F₀ * (2 * (#A : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_cast hF₀.le) (by positivity)
      _ = (2 : ℝ) ^ (n₀ + 1) * F₀ * (#A : ℝ) := by rw [pow_succ]; ring
  exact ⟨x, P', hxA, hP'_dim ▸ hPdim, hP'_prop, hshift_sub, hshift_img_sub, hP'_card, hP'_kprop⟩

end ShiftInCenteredGAP

end Papers.arxiv_2311_09399
