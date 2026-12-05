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
public import PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor
public import Papers.arxiv_2311_09399.LinearReductions
public import Papers.arxiv_2311_09399.DenseBox

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Case 2 Step 4: Coset Count Bound and Companion Operator Embedding

Formalization of Step 4 of Case 2 in the proof of Theorem 1 given Lemma 3.1 of Krachun and
Petrov (`arXiv:2311.09399v1`), proving the upper bound on the number of cosets of the Krylov
coordinate subspace `α` meeting `A`, constructing the companion integer operator `companionIntEnd`,
and embedding each single-coset slice `A_j ⊆ A` into a bounded integer box while preserving
both `circDilateExpansion` and sum-of-dilates cardinality. All results are proved under standard
Lean axioms.

## Main declarations

* `step4_card_cosets_le`: upper bound on the number of cosets of `α` meeting `A`.
* `companionIntEnd`, `companionIntEnd_def`, `companionIntEnd_apply`,
  `companionIntEnd_single_of_lt`, `companionIntEnd_single_last`: companion integer endomorphism
  of `T_ℤ.charpoly` on `Fin d → ℤ` and its action on standard basis vectors.
* `step4_companion_embedding`: `companionIntEnd T_ℤ` shares the same `circDilateExpansion` as
  `T_ℤ`, and every single-coset subset `A_j ⊆ A` embeds into `[-L₀, L₀]^d` preserving both
  cardinality and sum-of-dilates cardinality.

## Source correspondence

`arXiv:2311.09399v1`: Section 3.3, Case 2, Step 4 (ll. 674–681).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open Finset AddCommGroup

/-! ### 1. Coset count upper bound -/

section CosetCount

private lemma centeredProgression_dilate_volume_le {G : Type*}
    (P : CenteredProgression G) {k : ℕ} (hk : 1 ≤ k) :
    (P.dilate k).volume ≤ k ^ P.dim * P.volume := by
  rw [CenteredProgression.volume_def, CenteredProgression.volume_def]
  calc
    ∏ s : Fin P.dim, (2 * (k * P.length s) + 1)
      ≤ ∏ s : Fin P.dim, (k * (2 * P.length s + 1)) := by
        refine Finset.prod_le_prod fun s _ ↦ ?_
        have hmul : k * (2 * P.length s + 1) = 2 * (k * P.length s) + k := by ring
        omega
    _ = k ^ P.dim * ∏ s : Fin P.dim, (2 * P.length s + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma krylov_coord_linearIndependent {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (P : CenteredProgression (Fin d → ℤ))
    {k' lam : ℕ} (hlam : 1 ≤ lam) (j₀ : Fin P.dim)
    (hmem : ∀ j : Fin d, ((lam : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀)) ∈ (P.dilate k').toSet)
    (hIndep : LinearIndependent ℚ
      (fun j : Fin d ↦ fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ))) :
    LinearIndependent ℚ
      (fun j : Fin d ↦ fun s : Fin P.dim ↦
        (P.coord k' ((lam : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀)) s : ℚ)) := by
  let evalQ : (Fin P.dim → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun v i ↦ ∑ s : Fin P.dim, v s * (P.step s i : ℚ)
      map_add' := fun _ _ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hevalQ_u : ∀ j : Fin d,
      evalQ (fun s : Fin P.dim ↦
        (P.coord k' ((lam : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀)) s : ℚ)) =
      (lam : ℚ) • (fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ)) := fun j ↦ by
    ext i
    have hpe := congrFun (P.eval_coord (hmem j)) i
    rw [CenteredProgression.eval_def, Finset.sum_apply] at hpe
    simpa [evalQ, Pi.smul_apply, smul_eq_mul, mul_comm] using congrArg (algebraMap ℤ ℚ) hpe
  rw [Fintype.linearIndependent_iff] at hIndep ⊢
  intro g hg
  have h0 : evalQ (∑ j : Fin d, g j • (fun s : Fin P.dim ↦
      (P.coord k' ((lam : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀)) s : ℚ))) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at h0
  have hsum : ∑ j : Fin d, (g j * (lam : ℚ)) •
      (fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ)) = 0 := by
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hevalQ_u j, smul_smul]
  have hlam_ne : (lam : ℚ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by omega)
  exact fun j ↦ (mul_eq_zero.mp (hIndep (fun j ↦ g j * (lam : ℚ)) hsum j)).resolve_right hlam_ne

/-- Coset count upper bound for the partition of `A` into cosets of the Krylov coordinate
subspace `α`. -/
theorem step4_card_cosets_le {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (P : CenteredProgression (Fin d → ℤ)) (hP : P.IsProper)
    (A : Finset (Fin d → ℤ))
    (j₀ : Fin P.dim) (L lam k' : ℕ)
    (hlam : 1 ≤ lam) (hk' : 1 ≤ k')
    (hIndep : LinearIndependent ℚ
      (fun j : Fin d ↦ fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ))) :
    let w : Fin d → Fin d → ℤ := fun j ↦ (T_ℤ ^ (j : ℕ)) (P.step j₀)
    let u : Fin d → Fin P.dim → ℤ := fun j ↦ P.coord k' ((lam : ℤ) • w j)
    let α : Submodule ℚ (Fin P.dim → ℚ) :=
      Submodule.span ℚ (Set.range fun j : Fin d ↦ fun s ↦ (u j s : ℚ))
    (∀ j : Fin d, (lam : ℤ) • w j ∈ (P.dilate k').toFinset) →
    (∀ j : Fin d, ∀ s : Fin P.dim,
      u j s ≠ 0 → |u j s| ≤ (k' : ℤ) ∧ L ≤ k' * P.length s) →
    ∀ [DecidableEq ((Fin P.dim → ℚ) ⧸ α)],
      (A.image (fun a ↦ α.mkQ (fun s ↦ (P.coord 1 a s : ℚ)))).card *
          (L / (d * k' ^ 2 + 1) + 1) ^ d ≤ 2 ^ P.dim * P.toFinset.card := by
  intro w u α hw_mem hu_bound _
  classical
  set M := L / (d * k' ^ 2 + 1)
  have hu_mem : ∀ j : Fin d, ((lam : ℤ) • w j) ∈ (P.dilate k').toSet := fun j ↦ by
    have hm := hw_mem j
    rwa [← Finset.mem_coe, CenteredProgression.coe_toFinset] at hm
  have hu_indep : LinearIndependent ℚ (fun j : Fin d ↦ fun s : Fin P.dim ↦ (u j s : ℚ)) :=
    krylov_coord_linearIndependent T_ℤ P hlam j₀ hu_mem hIndep
  have hu_le : ∀ (j : Fin d) (s : Fin P.dim), |u j s| ≤ (k' : ℤ) := fun j s ↦ by
    by_cases h0 : u j s = 0
    · rw [h0, abs_zero]; exact Int.natCast_nonneg k'
    · exact (hu_bound j s h0).1
  let cosets := A.image (fun a ↦ α.mkQ (fun s ↦ (P.coord 1 a s : ℚ)))
  let mbox : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range (M + 1)
  have hmbox_card : mbox.card = (M + 1) ^ d := by simp [mbox, Fintype.card_piFinset]
  let rep : ((Fin P.dim → ℚ) ⧸ α) → Fin d → ℤ := fun c ↦
    if hc : c ∈ cosets then (Finset.mem_image.mp hc).choose else 0
  have hrep_q : ∀ c ∈ cosets, α.mkQ (fun s ↦ (P.coord 1 (rep c) s : ℚ)) = c := fun c hc ↦ by
    simp only [rep, hc, ↓reduceDIte]
    exact (Finset.mem_image.mp hc).choose_spec.2
  let Φ : ((Fin P.dim → ℚ) ⧸ α) × (Fin d → ℕ) → Fin P.dim → ℤ := fun p ↦
    P.coord 1 (rep p.1) + ∑ j : Fin d, (p.2 j : ℤ) • u j
  have hΦ_maps : ∀ p ∈ cosets ×ˢ mbox, Φ p ∈ (P.dilate 2).box := by
    rintro ⟨c, m⟩ hp
    obtain ⟨_, hm⟩ := Finset.mem_product.mp hp
    have hm_le : ∀ j : Fin d, m j ≤ M := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm j))
    refine (CenteredProgression.mem_box (P := P.dilate 2)).mpr fun (s : Fin P.dim) ↦ ?_
    have hrep_le : |P.coord 1 (rep c) s| ≤ (P.length s : ℤ) := by
      simpa using P.abs_coord_le 1 (rep c) s
    have hsum_le : |(∑ j : Fin d, (m j : ℤ) • u j) s| ≤ (P.length s : ℤ) := by
      rw [Finset.sum_apply]
      by_cases hall0 : ∀ j : Fin d, u j s = 0
      · rw [Finset.sum_eq_zero fun j _ ↦ by simp [hall0 j], abs_zero]
        exact Int.natCast_nonneg _
      · push Not at hall0
        obtain ⟨j₁, hj₁⟩ := hall0
        have hnat_le : d * M * k' ≤ P.length s := by
          have h1 : k' * (d * M * k') ≤ k' * P.length s := calc
            k' * (d * M * k') = M * (d * k' ^ 2) := by ring
            _ ≤ M * (d * k' ^ 2 + 1) := Nat.mul_le_mul_left M (Nat.le_succ _)
            _ ≤ L := Nat.div_mul_le_self L _
            _ ≤ k' * P.length s := (hu_bound j₁ s hj₁).2
          exact Nat.le_of_mul_le_mul_left h1 hk'
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            |((m j : ℤ) • u j) s| ≤ (M : ℤ) * (k' : ℤ) := fun j _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          exact mul_le_mul (Int.ofNat_le.mpr (hm_le j)) (hu_le j s) (abs_nonneg _)
            (Int.natCast_nonneg _)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        calc
          (d : ℤ) * ((M : ℤ) * (k' : ℤ)) = ((d * M * k' : ℕ) : ℤ) := by push_cast; ring
          _ ≤ (P.length s : ℤ) := Int.ofNat_le.mpr hnat_le
    dsimp only [Φ]
    rw [Pi.add_apply]
    calc
      |P.coord 1 (rep c) s + (∑ j : Fin d, (m j : ℤ) • u j) s|
        ≤ |P.coord 1 (rep c) s| + |(∑ j : Fin d, (m j : ℤ) • u j) s| := abs_add_le _ _
      _ ≤ (P.length s : ℤ) + (P.length s : ℤ) := add_le_add hrep_le hsum_le
      _ = ((2 * P.length s : ℕ) : ℤ) := by push_cast; ring
  have hΦ_inj : Set.InjOn Φ (↑(cosets ×ˢ mbox) : Set _) := by
    rintro ⟨c₁, m₁⟩ hp₁ ⟨c₂, m₂⟩ hp₂ heq
    obtain ⟨hc₁, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hc₂, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    have hq_u : ∀ j : Fin d, α.mkQ (fun s ↦ (u j s : ℚ)) = 0 := fun j ↦
      (Submodule.Quotient.mk_eq_zero α).mpr (Submodule.subset_span ⟨j, rfl⟩)
    have hq_Φ : ∀ c m,
        α.mkQ (fun s ↦ (Φ (c, m) s : ℚ)) = α.mkQ (fun s ↦ (P.coord 1 (rep c) s : ℚ)) := by
      intro c m
      have hfun : (fun s ↦ (Φ (c, m) s : ℚ)) = (fun s ↦ (P.coord 1 (rep c) s : ℚ)) +
          ∑ j : Fin d, (m j : ℚ) • (fun s ↦ (u j s : ℚ)) := by
        ext s; simp [Φ, Finset.sum_apply, Pi.smul_apply]
      rw [hfun, map_add, map_sum,
        Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hq_u j, smul_zero], add_zero]
    have hc_eq : c₁ = c₂ := by
      rw [← hrep_q c₁ hc₁, ← hrep_q c₂ hc₂, ← hq_Φ c₁ m₁, ← hq_Φ c₂ m₂, heq]
    subst hc_eq
    have hsum_eq : ∑ j : Fin d, (m₁ j : ℤ) • u j = ∑ j : Fin d, (m₂ j : ℤ) • u j :=
      add_left_cancel heq
    have hsum_Q : ∑ j : Fin d, ((m₁ j : ℚ) - (m₂ j : ℚ)) • (fun s ↦ (u j s : ℚ)) = 0 := by
      ext s
      have hcast := congrArg (algebraMap ℤ ℚ) (congrFun hsum_eq s)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcast
    rw [Fintype.linearIndependent_iff] at hu_indep
    have hm_eq : m₁ = m₂ := by
      ext j
      exact_mod_cast sub_eq_zero.mp (hu_indep (fun j ↦ (m₁ j : ℚ) - (m₂ j : ℚ)) hsum_Q j)
    rw [hm_eq]
  calc
    cosets.card * (M + 1) ^ d = (cosets ×ˢ mbox).card := by
      rw [Finset.card_product, hmbox_card]
    _ ≤ (P.dilate 2).box.card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
    _ = (P.dilate 2).volume := (P.dilate 2).card_box
    _ ≤ 2 ^ P.dim * P.volume := centeredProgression_dilate_volume_le P (by omega)
    _ = 2 ^ P.dim * P.toFinset.card := by rw [hP.card_toFinset_eq_volume]

end CosetCount

/-! ### 2. Companion integer operator -/

section CompanionOperator

/-- Companion integer endomorphism on `Fin d → ℤ` associated to `T_ℤ.charpoly`, mapping `e_j` to
`e_{j+1}` for `j + 1 < d` and `e_{d-1}` to `∑ i, (-T_ℤ.charpoly.coeff i) • e_i`. -/
noncomputable def companionIntEnd {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    Module.End ℤ (Fin d → ℤ) where
  toFun b i :=
    (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0) -
      T_ℤ.charpoly.coeff i.1 * b ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
  map_add' b₁ b₂ := by
    ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c b := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Definitional expansion of `companionIntEnd`. -/
theorem companionIntEnd_def {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    companionIntEnd T_ℤ =
      { toFun := fun b i ↦
          (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0) -
            T_ℤ.charpoly.coeff i.1 * b ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
        map_add' := fun b₁ b₂ ↦ by ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun c b ↦ by
          ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring } :=
  by rfl

/-- Coordinate formula for `companionIntEnd T_ℤ b i`. -/
@[simp, grind =]
theorem companionIntEnd_apply {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (b : Fin d → ℤ) (i : Fin d) :
    companionIntEnd T_ℤ b i =
      (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0) -
        T_ℤ.charpoly.coeff i.1 * b ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ := by
  rfl

/-- Action of `companionIntEnd T_ℤ` on non-terminal standard basis vectors `Pi.single j 1`. -/
theorem companionIntEnd_single_of_lt {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (j : Fin d) (hj : j.1 + 1 < d) :
    companionIntEnd T_ℤ (Pi.single j (1 : ℤ)) = Pi.single ⟨j.1 + 1, hj⟩ (1 : ℤ) := by
  ext i
  rw [companionIntEnd_apply]
  have hlast : (⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ : Fin d) ≠ j :=
    fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [Pi.single_eq_of_ne hlast, mul_zero, sub_zero, Pi.single_apply]
  by_cases hpos : 0 < i.1
  · simp only [hpos, ↓reduceDIte]
    by_cases heq : i = ⟨j.1 + 1, hj⟩
    · simp only [heq, ↓reduceIte]
      have hidx : (⟨(⟨j.1 + 1, hj⟩ : Fin d).1 - 1, by omega⟩ : Fin d) = j := by
        ext; simp
      rw [hidx, Pi.single_eq_same]
    · simp only [heq, ↓reduceIte]
      have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ j := fun h ↦ heq <| by
        apply Fin.ext
        have hv : i.1 - 1 = j.1 := congrArg Fin.val h
        change i.1 = j.1 + 1
        omega
      rw [Pi.single_eq_of_ne hne]
  · simp only [hpos, ↓reduceDIte]
    have hne : i ≠ ⟨j.1 + 1, hj⟩ := fun h ↦ by
      have hv : i.1 = j.1 + 1 := congrArg Fin.val h
      omega
    simp only [hne, ↓reduceIte]

/-- Action of `companionIntEnd T_ℤ` on the last standard basis vector `Pi.single ⟨d - 1, _⟩ 1`. -/
theorem companionIntEnd_single_last {d : ℕ} (hd : 1 ≤ d) (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    companionIntEnd T_ℤ (Pi.single ⟨d - 1, by omega⟩ (1 : ℤ)) =
      fun i : Fin d ↦ -T_ℤ.charpoly.coeff i.1 := by
  ext i
  rw [companionIntEnd_apply, Pi.single_eq_same, mul_one]
  split_ifs with hpos
  · have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
      have hv : i.1 - 1 = d - 1 := congrArg Fin.val h
      omega
    rw [Pi.single_eq_of_ne hne, zero_sub]
  · rw [zero_sub]

private lemma charpoly_natDegree_fin {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    T_ℤ.charpoly.natDegree = d := by
  rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]

private lemma krylov_pow_d_eq {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (w₀ : Fin d → ℤ) :
    (T_ℤ ^ d) w₀ = ∑ i : Fin d, (-T_ℤ.charpoly.coeff i.1) • (T_ℤ ^ (i : ℕ)) w₀ := by
  have hmonic : T_ℤ.charpoly.Monic := T_ℤ.charpoly_monic
  have hdeg : T_ℤ.charpoly.natDegree = d := charpoly_natDegree_fin T_ℤ
  have hlead : T_ℤ.charpoly.coeff d = 1 :=
    (congrArg T_ℤ.charpoly.coeff hdeg.symm).trans hmonic.coeff_natDegree
  have hdecomp : T_ℤ.charpoly =
      Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (T_ℤ.charpoly.coeff i.1) *
        Polynomial.X ^ (i : ℕ) := by
    calc T_ℤ.charpoly
        = ∑ i ∈ Finset.range (T_ℤ.charpoly.natDegree + 1),
            Polynomial.C (T_ℤ.charpoly.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow T_ℤ.charpoly
      _ = ∑ i ∈ Finset.range (d + 1),
            Polynomial.C (T_ℤ.charpoly.coeff i) * Polynomial.X ^ i := by rw [hdeg]
      _ = Polynomial.C (T_ℤ.charpoly.coeff d) * Polynomial.X ^ d +
            ∑ i ∈ Finset.range d, Polynomial.C (T_ℤ.charpoly.coeff i) * Polynomial.X ^ i := by
          rw [Finset.sum_range_succ, add_comm]
      _ = Polynomial.X ^ d + ∑ i : Fin d,
            Polynomial.C (T_ℤ.charpoly.coeff i.1) * Polynomial.X ^ (i : ℕ) := by
          rw [hlead, map_one, one_mul, ← Fin.sum_univ_eq_sum_range]
  have haeval0 : Polynomial.aeval T_ℤ T_ℤ.charpoly w₀ = 0 := by
    rw [LinearMap.aeval_self_charpoly]; rfl
  rw [hdecomp] at haeval0
  simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp] at haeval0
  have hneg : (T_ℤ ^ d) w₀ = -∑ i : Fin d, T_ℤ.charpoly.coeff i.1 • (T_ℤ ^ (i : ℕ)) w₀ :=
    eq_neg_of_add_eq_zero_left haeval0
  rw [hneg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (neg_smul _ _).symm

private lemma krylov_intertwine_companion {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (w₀ : Fin d → ℤ) (b : Fin d → ℤ) :
    ∑ i : Fin d, (companionIntEnd T_ℤ b i) • (T_ℤ ^ (i : ℕ)) w₀ =
      T_ℤ (∑ i : Fin d, b i • (T_ℤ ^ (i : ℕ)) w₀) := by
  by_cases hd0 : d = 0
  · subst hd0; exact Subsingleton.elim _ _
  · let last : Fin d := ⟨d - 1, by omega⟩
    rw [map_sum]
    have hrhs_split : ∑ i : Fin d, T_ℤ (b i • (T_ℤ ^ (i : ℕ)) w₀) =
        (∑ i ∈ Finset.univ.erase last, b i • (T_ℤ ^ (i.1 + 1)) w₀) +
          b last • (T_ℤ ^ d) w₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul, pow_succ', mul_apply_eq_comp]
      · rw [map_zsmul, show T_ℤ ((T_ℤ ^ last.1) w₀) = (T_ℤ ^ d) w₀ from by
          rw [← mul_apply_eq_comp, ← pow_succ', show last.1 + 1 = d by dsimp [last]; omega]]
    rw [hrhs_split, krylov_pow_d_eq T_ℤ w₀, Finset.smul_sum]
    have hlhs_split : ∑ i : Fin d, (companionIntEnd T_ℤ b i) • (T_ℤ ^ (i : ℕ)) w₀ =
        (∑ i : Fin d, (if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0) • (T_ℤ ^ (i : ℕ)) w₀) +
        (∑ i : Fin d, (b last * (-T_ℤ.charpoly.coeff i.1)) • (T_ℤ ^ (i : ℕ)) w₀) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [companionIntEnd_apply, ← add_smul]
      congr 1; ring
    rw [hlhs_split]
    congr 1
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      simp only [lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 1, by
        have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        omega⟩) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        refine Finset.mem_erase.mpr ⟨fun he ↦ ?_, Finset.mem_univ _⟩
        have hval := congrArg Fin.val he; dsimp [last] at hval; omega
      · have hpos₁ : 0 < i₁.1 :=
          Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
        have hpos₂ : 0 < i₂.1 :=
          Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
        have hval := congrArg Fin.val heq; ext; dsimp at hval; omega
      · have hne : j ≠ last := (Finset.mem_erase.mp hj).1
        have hlt : j.1 + 1 < d := by
          have : j.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h); omega
        refine ⟨⟨j.1 + 1, hlt⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega, Finset.mem_univ _⟩, ?_⟩
        ext; simp
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        simp [hpos, show i.1 - 1 + 1 = i.1 by omega]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]

end CompanionOperator

/-! ### 3. Companion-operator box embedding for single-coset slices -/

section CompanionEmbedding

private lemma centeredProgression_eval_sum {G ι : Type*} [AddCommGroup G]
    (P : CenteredProgression G) (s : Finset ι) (f : ι → Fin P.dim → ℤ) :
    P.eval (∑ i ∈ s, f i) = ∑ i ∈ s, P.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.eval_add, ih]

/-- Under linear independence of the Krylov orbit and the Step 2 coordinate bounds,
`companionIntEnd T_ℤ` has the same `circDilateExpansion` as `T_ℤ`, and every subset `A_j ⊆ A`
contained in a single coset of `α` embeds into `[-L₀, L₀]^d` preserving both cardinality and
sum-of-dilates cardinality. -/
theorem step4_companion_embedding {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (P : CenteredProgression (Fin d → ℤ))
    (A : Finset (Fin d → ℤ)) (hAP : A ⊆ P.toFinset)
    (j₀ : Fin P.dim) (L lam k' : ℕ)
    (hL : ∀ s, P.length s ≤ L)
    (hIndep : LinearIndependent ℚ
      (fun j : Fin d ↦ fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ))) :
    let w : Fin d → Fin d → ℤ := fun j ↦ (T_ℤ ^ (j : ℕ)) (P.step j₀)
    let u : Fin d → Fin P.dim → ℤ := fun j ↦ P.coord k' ((lam : ℤ) • w j)
    let α : Submodule ℚ (Fin P.dim → ℚ) :=
      Submodule.span ℚ (Set.range fun j : Fin d ↦ fun s ↦ (u j s : ℚ))
    let D₂ := (coeffDenomBound k' P.dim).factorial
    let L₀ := D₂ * coeffNumBound k' P.dim * 2 * L * lam
    (∀ j : Fin d, (lam : ℤ) • w j ∈ (P.dilate k').toFinset) →
    (∀ j : Fin d, ∀ s : Fin P.dim,
      u j s ≠ 0 → |u j s| ≤ (k' : ℤ) ∧ L ≤ k' * P.length s) →
    (intEndToReal (companionIntEnd T_ℤ)).circDilateExpansion =
        (intEndToReal T_ℤ).circDilateExpansion ∧
      ∀ A_j : Finset (Fin d → ℤ), A_j ⊆ A →
        (∀ a₁ ∈ A_j, ∀ a₂ ∈ A_j,
          (fun s ↦ ((P.coord 1 a₁ s - P.coord 1 a₂ s : ℤ) : ℚ)) ∈ α) →
        ∃ B_j : Finset (Fin d → ℤ),
          B_j.card = A_j.card ∧
          (∀ b ∈ B_j, ∀ k : Fin d, |b k| ≤ (L₀ : ℤ)) ∧
          (Finset.sumDilate (companionIntEnd T_ℤ) B_j).card = (Finset.sumDilate T_ℤ A_j).card := by
  classical
  intro w u α D₂ L₀ hw_mem hu_bound
  set wQ : Fin d → Fin d → ℚ := fun k i ↦ (w k i : ℚ)
  have hpart_a : (intEndToReal (companionIntEnd T_ℤ)).circDilateExpansion =
      (intEndToReal T_ℤ).circDilateExpansion := by
    let ΨQ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
      { toFun := fun b ↦ ∑ k : Fin d, b k • wQ k
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c b ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul] }
    have hΨQ_inj : Function.Injective ΨQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro b hb
      rw [Fintype.linearIndependent_iff] at hIndep
      exact funext (hIndep b hb)
    let eQ : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ) := LinearEquiv.ofInjectiveEndo ΨQ hΨQ_inj
    have hconj : eQ.conj (intEndToRat (companionIntEnd T_ℤ)) = intEndToRat T_ℤ := by
      apply LinearMap.ext_on (Pi.basisFun ℚ (Fin d)).span_eq
      rintro _ ⟨k, rfl⟩
      have hcomm_int : ∀ b : Fin d → ℤ,
          ΨQ (intEndToRat (companionIntEnd T_ℤ) (fun i ↦ (b i : ℚ))) =
            intEndToRat T_ℤ (ΨQ (fun i ↦ (b i : ℚ))) := fun b ↦ by
        rw [intEndToRat_apply_int]
        have hΨb : ΨQ (fun i ↦ (b i : ℚ)) = fun i ↦ ((∑ j : Fin d, b j • w j) i : ℚ) := by
          ext i; simp [ΨQ, wQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hΨcb : ΨQ (fun i ↦ (companionIntEnd T_ℤ b i : ℚ)) =
            fun i ↦ ((∑ j : Fin d, companionIntEnd T_ℤ b j • w j) i : ℚ) := by
          ext i; simp [ΨQ, wQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hΨb, hΨcb, intEndToRat_apply_int, krylov_intertwine_companion T_ℤ (P.step j₀) b]
      have hcomm_all : ∀ v : Fin d → ℚ,
          ΨQ (intEndToRat (companionIntEnd T_ℤ) v) = intEndToRat T_ℤ (ΨQ v) := by
        intro v
        have hv : v =
            ∑ j : Fin d, v j • (fun i ↦ (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℚ)) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv, map_sum, map_sum]
        conv_rhs => rw [hv, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, map_smul, map_smul, map_smul, hcomm_int]
      have heQ_symm : ΨQ (eQ.symm (Pi.basisFun ℚ (Fin d) k)) = Pi.basisFun ℚ (Fin d) k :=
        eQ.apply_symm_apply _
      rw [LinearEquiv.conj_apply]
      exact (hcomm_all (eQ.symm (Pi.basisFun ℚ (Fin d) k))).trans
        (congrArg (intEndToRat T_ℤ) heQ_symm)
    have hchar_rat :
        (intEndToRat (companionIntEnd T_ℤ)).charpoly = (intEndToRat T_ℤ).charpoly := by
      rw [← hconj, eQ.charpoly_conj]
    have hchar_real : (intEndToReal (companionIntEnd T_ℤ)).charpoly =
        (intEndToReal T_ℤ).charpoly := by
      rw [LinearMap.charpoly_real_eq_map_rat (companionIntEnd T_ℤ)
            (intEndToRat (companionIntEnd T_ℤ)) (intEndToReal (companionIntEnd T_ℤ))
            (intEndToRat_apply_int _) (intEndToReal_apply_int _),
          LinearMap.charpoly_real_eq_map_rat T_ℤ (intEndToRat T_ℤ) (intEndToReal T_ℤ)
            (intEndToRat_apply_int _) (intEndToReal_apply_int _),
          hchar_rat]
    rw [LinearMap.circDilateExpansion_def, LinearMap.circDilateExpansion_def, hchar_real]
  refine ⟨hpart_a, fun A_j hAj_sub hAj_coset ↦ ?_⟩
  rcases A_j.eq_empty_or_nonempty with rfl | hAj_ne
  · exact ⟨∅, rfl, fun _ hb ↦ (Finset.notMem_empty _ hb).elim, by simp⟩
  have hu_le : ∀ (j : Fin d) (s : Fin P.dim), |u j s| ≤ (k' : ℤ) := fun j s ↦ by
    by_cases h0 : u j s = 0
    · rw [h0, abs_zero]; exact Int.natCast_nonneg k'
    · exact (hu_bound j s h0).1
  have hu_eval : ∀ j : Fin d, P.eval (u j) = (lam : ℤ) • w j := fun j ↦ by
    have hm := hw_mem j
    rw [← Finset.mem_coe, CenteredProgression.coe_toFinset] at hm
    exact P.eval_coord hm
  obtain ⟨a₀, ha₀⟩ := hAj_ne
  let Ψ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) :=
    { toFun := fun b ↦ ∑ k : Fin d, b k • w k
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    intro b₁ b₂ hEq
    have h0 : ∑ k : Fin d, ((b₁ k - b₂ k : ℤ) : ℚ) • wQ k = 0 := by
      ext i
      have hcast := congrArg (algebraMap ℤ ℚ) (congrFun hEq i)
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_mul, eq_intCast] at hcast
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, wQ,
        Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcast
    rw [Fintype.linearIndependent_iff] at hIndep
    ext k
    exact sub_eq_zero.mp
      (Int.cast_injective (α := ℚ) (hIndep (fun k ↦ ((b₁ k - b₂ k : ℤ) : ℚ)) h0 k))
  have hΨ_intertwine : ∀ b : Fin d → ℤ, Ψ (companionIntEnd T_ℤ b) = T_ℤ (Ψ b) :=
    fun b ↦ krylov_intertwine_companion T_ℤ (P.step j₀) b
  have hex_b : ∀ a ∈ A_j, ∃ b : Fin d → ℤ,
      (∀ k : Fin d, |b k| ≤ (L₀ : ℤ)) ∧ Ψ b = (D₂ : ℤ) • (a - a₀) := by
    intro a ha
    set δ : Fin P.dim → ℤ := P.coord 1 a - P.coord 1 a₀
    have hδ_mem : (fun s ↦ (δ s : ℚ)) ∈ α := by simpa [δ] using hAj_coset a ha a₀ ha₀
    obtain ⟨s_a, hs_pos, hs_le, c_a, hs_comb, hc_le⟩ :=
      exists_int_linear_combination_bounded u hu_le δ hδ_mem
    have hδ_sup : (Finset.univ.sup fun s : Fin P.dim ↦ (δ s).natAbs) ≤ 2 * L := by
      refine Finset.sup_le fun s _ ↦ ?_
      have h1 := P.abs_coord_le 1 a s
      have h2 := P.abs_coord_le 1 a₀ s
      simp only [Nat.cast_one, one_mul] at h1 h2
      have habs : |δ s| ≤ 2 * (P.length s : ℤ) := calc
        |P.coord 1 a s - P.coord 1 a₀ s| ≤ |P.coord 1 a s| + |P.coord 1 a₀ s| := abs_sub _ _
        _ ≤ (P.length s : ℤ) + (P.length s : ℤ) := add_le_add h1 h2
        _ = 2 * (P.length s : ℤ) := by ring
      rw [Int.abs_eq_natAbs] at habs
      exact (show (δ s).natAbs ≤ 2 * P.length s by exact_mod_cast habs).trans
        (Nat.mul_le_mul_left 2 (hL s))
    have hsnat_pos : 1 ≤ s_a.natAbs := by omega
    have hsnat_le : s_a.natAbs ≤ coeffDenomBound k' P.dim := by
      have : (s_a.natAbs : ℤ) = s_a := Int.natAbs_of_nonneg (by omega); omega
    obtain ⟨q_a, hq_a⟩ := Nat.dvd_factorial hsnat_pos hsnat_le
    have hq_le : q_a ≤ D₂ := by
      have : 1 * q_a ≤ s_a.natAbs * q_a := Nat.mul_le_mul_right q_a hsnat_pos; omega
    have hq_mul : (q_a : ℤ) * s_a = (D₂ : ℤ) := by
      have hs_eq : (s_a.natAbs : ℤ) = s_a := Int.natAbs_of_nonneg (by omega)
      rw [← hs_eq]
      exact_mod_cast (mul_comm q_a s_a.natAbs).trans hq_a.symm
    let b : Fin d → ℤ := fun k ↦ (q_a : ℤ) * c_a k * (lam : ℤ)
    refine ⟨b, fun k ↦ ?_, ?_⟩
    · dsimp only [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q_a),
        abs_of_nonneg (Int.natCast_nonneg lam)]
      have hck : |c_a k| ≤ (coeffNumBound k' P.dim : ℤ) * (2 * L : ℤ) :=
        (hc_le k).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hδ_sup)
          (Int.natCast_nonneg _))
      calc
        (q_a : ℤ) * |c_a k| * (lam : ℤ)
          ≤ (D₂ : ℤ) * ((coeffNumBound k' P.dim : ℤ) * (2 * L : ℤ)) * (lam : ℤ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (Int.ofNat_le.mpr hq_le) hck (abs_nonneg _) (Int.natCast_nonneg _))
              (Int.natCast_nonneg _)
        _ = (L₀ : ℤ) := by dsimp only [L₀]; push_cast; ring
    · have haP : a ∈ (P.dilate 1).toSet := by
        simpa [CenteredProgression.dilate_one, ← CenteredProgression.coe_toFinset] using
          hAP (hAj_sub ha)
      have ha₀P : a₀ ∈ (P.dilate 1).toSet := by
        simpa [CenteredProgression.dilate_one, ← CenteredProgression.coe_toFinset] using
          hAP (hAj_sub ha₀)
      have heval_eq : P.eval (s_a • δ) = ∑ k : Fin d, c_a k • ((lam : ℤ) • w k) := by
        rw [hs_comb, centeredProgression_eval_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [P.eval_zsmul, hu_eval k]
      have hPδ : P.eval δ = a - a₀ := by
        dsimp only [δ]; rw [P.eval_sub, P.eval_coord haP, P.eval_coord ha₀P]
      calc
        Ψ b = ∑ k : Fin d, ((q_a : ℤ) * c_a k * (lam : ℤ)) • w k := rfl
        _ = (q_a : ℤ) • ∑ k : Fin d, c_a k • ((lam : ℤ) • w k) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul, smul_smul, mul_assoc]
        _ = (q_a : ℤ) • P.eval (s_a • δ) := by rw [heval_eq]
        _ = ((q_a : ℤ) * s_a) • (a - a₀) := by rw [P.eval_zsmul, hPδ, smul_smul]
        _ = (D₂ : ℤ) • (a - a₀) := by rw [hq_mul]
  let φ : (Fin d → ℤ) → (Fin d → ℤ) := fun a ↦
    if ha : a ∈ A_j then (hex_b a ha).choose else 0
  have hφ_bound : ∀ a ∈ A_j, ∀ k : Fin d, |φ a k| ≤ (L₀ : ℤ) := fun a ha ↦ by
    simp only [φ, ha, ↓reduceDIte]; exact (hex_b a ha).choose_spec.1
  have hφ_Ψ : ∀ a ∈ A_j, Ψ (φ a) = (D₂ : ℤ) • (a - a₀) := fun a ha ↦ by
    simp only [φ, ha, ↓reduceDIte]; exact (hex_b a ha).choose_spec.2
  have hD₂_ne : (D₂ : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hφ_inj : Set.InjOn φ (A_j : Set (Fin d → ℤ)) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    have h1 := congrArg Ψ heq
    rw [hφ_Ψ a₁ ha₁, hφ_Ψ a₂ ha₂] at h1
    exact sub_left_injective (smul_right_injective (Fin d → ℤ) hD₂_ne h1)
  let B_j : Finset (Fin d → ℤ) := A_j.image φ
  refine ⟨B_j, Finset.card_image_of_injOn hφ_inj, ?_, ?_⟩
  · intro b hb k
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hφ_bound a ha k
  · let g : (Fin d → ℤ) → (Fin d → ℤ) := fun z ↦ (D₂ : ℤ) • (z - (a₀ + T_ℤ a₀))
    have hg_inj : Function.Injective g := fun z₁ z₂ h ↦
      sub_left_injective (smul_right_injective (Fin d → ℤ) hD₂_ne h)
    have himg : (Finset.sumDilate (companionIntEnd T_ℤ) B_j).image Ψ =
      (Finset.sumDilate T_ℤ A_j).image g := by
      ext z
      simp only [Finset.mem_image, Finset.mem_sumDilate, B_j]
      constructor
      · rintro ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, rfl⟩
        refine ⟨a₁ + T_ℤ a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, ?_⟩
        rw [map_add, hΨ_intertwine, hφ_Ψ a₁ ha₁, hφ_Ψ a₂ ha₂, map_zsmul, map_sub, ← smul_add]
        dsimp only [g]; congr 1; abel
      · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
        refine ⟨φ a₁ + companionIntEnd T_ℤ (φ a₂),
          ⟨φ a₁, ⟨a₁, ha₁, rfl⟩, φ a₂, ⟨a₂, ha₂, rfl⟩, rfl⟩, ?_⟩
        rw [map_add, hΨ_intertwine, hφ_Ψ a₁ ha₁, hφ_Ψ a₂ ha₂, map_zsmul, map_sub, ← smul_add]
        dsimp only [g]; congr 1; abel
    rw [← Finset.card_image_of_injective _ hΨ_inj, himg, Finset.card_image_of_injective _ hg_inj]

end CompanionEmbedding

end Papers.arxiv_2311_09399
