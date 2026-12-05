module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Demirhan, Jacob Miller, Yixu Qiu,
   Thomas J. Tucker, Zheng Zhu, "Transitive and non-transitive subgroups of permutation groups",
   arXiv:2311.11497 (v1), https://arxiv.org/abs/2311.11497v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.PrimeDegree.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Papers.arxiv_2311_11497.WreathEmbedding

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unrepaired Statements in `arXiv:2311.11497v1`

This module formalizes explicit counterexamples on genuine permutation-group carriers under
standard Lean axioms for the five statement discrepancies in
`main.tex` (`arXiv:2311.11497v1`):

1. **Wreath embedding without normality of $N_2$**:
   `Papers.arxiv_2311_11497.counterexample_prop_theta_not_normal` exhibits
   $G = S_3 \times S_3 \le S_6$ with transitive normal $N_1 = S_3 \times \{1\}$ and
   non-normal, non-transitive diagonal $N_2 = \Delta(S_3)$ ($|N_1| = |N_2| = 6$) admitting
   no wreath embedding into $S_2 \wr S_3$ with transitive block images.
2. **Literal affine containment without conjugacy**:
   `Papers.arxiv_2311_11497.counterexample_burnside_not_literal_affine` exhibits the
   order-$5$ cyclic transitive subgroup
   $A = \langle (0\;1\;3\;4\;2) \rangle \le \mathrm{Sym}(\mathrm{ZMod}\,5)$, which is neither
   $2$-pretransitive nor contains a nonabelian simple normal subgroup, yet is not literally
   contained in `Equiv.Perm.affinePermSubgroup 5`.
3. **Normal subgroup containment in composite degree**:
   `Papers.arxiv_2311_11497.counterexample_contain_composite_degree` exhibits
   $G \cong A_5 \times C_2 \le S_{12}$ with transitive simple normal $H \cong A_5$
   ($3 \nmid [G : H] = 2$) and nontrivial normal $N \cong C_2$ ($3 \mid [G : N] = 60$) such
   that $\neg (H \le N)$.
4. **Prime-degree index divisibility with $S_p$ instead of $S_q$**:
   `Papers.arxiv_2311_11497.counterexample_lemma_pq_perm_prime` exhibits $p = 3 < q = 5$
   ($3 \nmid 5 - 1$), $A = \top \le S_3$, and $B = \bot \trianglelefteq A$ with $3 \mid [A : B] = 6$
   and $5 \nmid [A : B]$.
5. **Product-of-projections index formula**:
   `Papers.arxiv_2311_11497.counterexample_product_index_projections` exhibits
   $A = \{(\sigma, \tau) \in S_3 \times S_3 \mid \mathrm{sign}(\sigma) = \mathrm{sign}(\tau)\}$
   and $B = \bot \trianglelefteq A$ with $[A : B] = 18$, whereas any normal subgroups
   $M_i \trianglelefteq \pi_i(A) = S_3$ satisfy $[S_3 : M_1][S_3 : M_2] \neq 18$.

## Main declarations

- `Papers.arxiv_2311_11497.counterexample_prop_theta_not_normal`
- `Papers.arxiv_2311_11497.counterexample_burnside_not_literal_affine`
- `Papers.arxiv_2311_11497.counterexample_contain_composite_degree`
- `Papers.arxiv_2311_11497.counterexample_lemma_pq_perm_prime`
- `Papers.arxiv_2311_11497.counterexample_product_index_projections`

## Source correspondence

- Proposition 3.1: `counterexample_prop_theta_not_normal`.
- Theorem 4.2: `counterexample_burnside_not_literal_affine`.
- Lemma 4.1: `counterexample_contain_composite_degree`.
- Proposition 4.1 / Lemma 4.2:
  `counterexample_lemma_pq_perm_prime`.
- Lemma 5.1: `counterexample_product_index_projections`.

## Formalization Notes

All five items above are formalized with explicit counterexamples on genuine permutation groups.
-/

@[expose] public section

namespace Papers.arxiv_2311_11497

open scoped Pointwise

/-! ### Erratum 1: Wreath Embedding Without Normality of `N₂` -/

/-- Counterexample to the unrepaired wreath-embedding statement when `N₂` is not assumed normal:
for `p = 2` and `q = 3`, there exist a transitive subgroup `G ≤ Equiv.Perm (Fin (2 * 3))`, a
normal transitive subgroup `N₁`, and a non-normal, non-transitive subgroup `N₂` with
`Nat.card N₁ = Nat.card N₂` admitting no injective homomorphism `θ : G →* PermWreath 2 3`
mapping `N₁` transitively onto `Fin 2 × Fin 3` and `N₂` into `ker(wreathTopProj 2 3)` with
transitive block images on `Fin 3`. -/
theorem counterexample_prop_theta_not_normal :
    ∃ (G : Subgroup (Equiv.Perm (Fin (2 * 3))))
      (N₁ N₂ : Subgroup G) (_ : N₁.Normal),
      ¬ N₂.Normal ∧
      MulAction.IsPretransitive G (Fin (2 * 3)) ∧
      MulAction.IsPretransitive N₁ (Fin (2 * 3)) ∧
      ¬ MulAction.IsPretransitive N₂ (Fin (2 * 3)) ∧
      Nat.card N₁ = Nat.card N₂ ∧
      ∀ θ : G →* PermWreath 2 3,
        Function.Injective θ →
        MulAction.IsPretransitive (Subgroup.map θ N₁) (Fin 2 × Fin 3) →
        Subgroup.map θ N₂ ≤ (wreathTopProj 2 3).ker →
        ¬ ∀ i : Fin 2,
          MulAction.IsPretransitive (wreathBlockImage 2 3 i (Subgroup.map θ N₂)) (Fin 3) := by
  obtain ⟨G, N₁, N₂, hN₁, hG, hN₁t, hN₂nt, hcard, hno⟩ :=
    exists_wreath_embedding_counterexample_of_not_normal
  have hN₂_not_norm : ¬ N₂.Normal := by
    intro hN₂
    obtain ⟨θ, h1, h2, h3, h4⟩ :=
      exists_wreath_embedding_of_normal_nonTransitive
        Nat.prime_two Nat.prime_three (by decide) G hG N₁ N₂ hN₁t hN₂nt hcard
    exact hno θ h1 h2 h3 h4
  exact ⟨G, N₁, N₂, hN₁, hN₂_not_norm, hG, hN₁t, hN₂nt, hcard, hno⟩

/-! ### Erratum 2: Literal Affine Containment Without Conjugacy -/

/-- Counterexample to literal affine containment without conjugacy: for `q = 5`, the cyclic
subgroup `A = ⟨(0 1 3 4 2)⟩ ≤ Equiv.Perm (ZMod 5)` acts pretransitively on `ZMod 5`, is neither
`2`-pretransitive nor contains a nonabelian simple normal subgroup, yet is not contained in
`Equiv.Perm.affinePermSubgroup 5`. -/
theorem counterexample_burnside_not_literal_affine :
    ∃ A : Subgroup (Equiv.Perm (ZMod 5)),
      MulAction.IsPretransitive A (ZMod 5) ∧
      ¬ (A ≤ Equiv.Perm.affinePermSubgroup 5) ∧
      ¬ MulAction.IsMultiplyPretransitive A (ZMod 5) 2 ∧
      ¬ ∃ B : Subgroup A, B.Normal ∧ IsSimpleGroup B ∧ ¬ IsMulCommutative B := by
  let f : ZMod 5 → ZMod 5 := ![1, 3, 0, 4, 2]
  let gFun : ZMod 5 → ZMod 5 := ![2, 0, 4, 1, 3]
  let σ : Equiv.Perm (ZMod 5) :=
    ⟨f, gFun, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  let A : Subgroup (Equiv.Perm (ZMod 5)) := Subgroup.zpowers σ
  have hσ5 : σ ^ 5 = 1 := by decide
  have hA_mem : ∀ g ∈ A, g = 1 ∨ g = σ ∨ g = σ ^ 2 ∨ g = σ ^ 3 ∨ g = σ ^ 4 := by
    intro g hg
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hnn : 0 ≤ j % 5 := Int.emod_nonneg j (by decide)
    have hlt : j % 5 < 5 := Int.emod_lt_of_pos j (by decide)
    let m : ℕ := (j % 5).toNat
    have hm_lt : m < 5 := by omega
    have hm_int : (m : ℤ) = j % 5 := Int.toNat_of_nonneg hnn
    have hpow : σ ^ j = σ ^ m := by
      have h5z : σ ^ (5 : ℤ) = 1 := hσ5
      calc
        σ ^ j = σ ^ (5 * (j / 5) + j % 5) := by conv_lhs => rw [← Int.mul_ediv_add_emod j 5]
        _ = (σ ^ (5 : ℤ)) ^ (j / 5) * σ ^ (m : ℤ) := by rw [zpow_add, zpow_mul, hm_int]
        _ = σ ^ m := by rw [h5z, one_zpow, one_mul, zpow_natCast]
    rw [hpow]
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with hm | hm | hm | hm | hm
    · rw [hm]; exact Or.inl (by decide)
    · rw [hm]; exact Or.inr (Or.inl (by decide))
    · rw [hm]; exact Or.inr (Or.inr (Or.inl (by decide)))
    · rw [hm]; exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    · rw [hm]; exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  have hA_trans : MulAction.IsPretransitive A (ZMod 5) := by
    refine ⟨fun x y ↦ ?_⟩
    have horb0 : ∀ z : ZMod 5, ∃ k : ℕ, (σ ^ k) 0 = z := by
      intro z
      have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
        have hval : z.val < 5 := ZMod.val_lt z
        have hcast : (z.val : ZMod 5) = z := ZMod.natCast_zmod_val z
        rw [← hcast]
        generalize z.val = v at hval
        have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    obtain ⟨kx, hkx⟩ := horb0 x
    obtain ⟨ky, hky⟩ := horb0 y
    refine ⟨⟨σ ^ (ky : ℤ) * (σ ^ (kx : ℤ))⁻¹,
      A.mul_mem (Subgroup.zpow_mem_zpowers σ _) (A.inv_mem (Subgroup.zpow_mem_zpowers σ _))⟩, ?_⟩
    change (σ ^ (ky : ℤ) * (σ ^ (kx : ℤ))⁻¹) x = y
    rw [Equiv.Perm.mul_apply]
    have hkx_inv : (σ ^ (kx : ℤ))⁻¹ x = 0 := by
      apply (σ ^ (kx : ℤ)).injective
      change (σ ^ (kx : ℤ)) ((σ ^ (kx : ℤ)).symm x) = _
      rw [Equiv.apply_symm_apply, zpow_natCast, hkx]
    rw [hkx_inv, zpow_natCast, hky]
  have hnot_affine : ¬ (A ≤ Equiv.Perm.affinePermSubgroup 5) := by
    intro hle
    have hσ_aff : σ ∈ Equiv.Perm.affinePermSubgroup 5 := hle (Subgroup.mem_zpowers σ)
    obtain ⟨a, b, hab⟩ := (Equiv.Perm.mem_affinePermSubgroup_iff).mp hσ_aff
    have hb : b = 1 := by
      have h0 := hab 0
      have hσ0 : σ 0 = 1 := by decide
      rw [hσ0, mul_zero, zero_add] at h0
      exact h0.symm
    have ha : (a : ZMod 5) = 2 := by
      have h1 := hab 1
      have hσ1 : σ 1 = 3 := by decide
      rw [hσ1, hb, mul_one] at h1
      exact (eq_sub_of_add_eq h1.symm).trans (by decide)
    have h3 := hab 3
    have hσ3 : σ 3 = 4 := by decide
    rw [hσ3, ha, hb] at h3
    exact absurd h3 (by decide)
  have hnot_two : ¬ MulAction.IsMultiplyPretransitive A (ZMod 5) 2 := by
    intro h2
    rw [MulAction.is_two_pretransitive_iff] at h2
    obtain ⟨⟨g, hgA⟩, hg0, hg1⟩ :=
      h2 (a := (0 : ZMod 5)) (b := 1) (c := 0) (d := 2) (by decide) (by decide)
    have hg0' : g 0 = 0 := hg0
    have hg1' : g 1 = 2 := hg1
    rcases hA_mem g hgA with rfl | rfl | rfl | rfl | rfl
    · exact absurd hg1' (by decide)
    · exact absurd hg0' (by decide)
    · exact absurd hg0' (by decide)
    · exact absurd hg0' (by decide)
    · exact absurd hg0' (by decide)
  have hno_nonab : ¬ ∃ B : Subgroup A, B.Normal ∧ IsSimpleGroup B ∧ ¬ IsMulCommutative B := by
    rintro ⟨B, _, _, hnonab⟩
    have hcyc : IsCyclic A := inferInstance
    have hcomm : IsMulCommutative A := inferInstance
    exact hnonab inferInstance
  exact ⟨A, hA_trans, hnot_affine, hnot_two, hno_nonab⟩

/-! ### Erratum 3: Normal Subgroup Containment in Composite Degree -/

private lemma card_alternatingGroup_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
  have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  rw [hperm] at h2
  omega

private lemma exists_a5_commuting_involution_fin12 :
    ∃ (ψ : alternatingGroup (Fin 5) →* Equiv.Perm (Fin 12)) (τ₀ : Equiv.Perm (Fin 12)),
      Function.Injective ψ ∧
      MulAction.IsPretransitive ψ.range (Fin 12) ∧
      τ₀ ≠ 1 ∧
      τ₀ ^ 2 = 1 ∧
      (∀ a : alternatingGroup (Fin 5), ψ a * τ₀ = τ₀ * ψ a) := by
  let A5 := alternatingGroup (Fin 5)
  have hcardA5 : Nat.card A5 = 60 := card_alternatingGroup_five
  have hc_mem : finRotate 5 ∈ A5 := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let c : A5 := ⟨finRotate 5, hc_mem⟩
  have hc_pow : c ^ 5 = 1 := Subtype.ext (by change finRotate 5 ^ 5 = 1; decide)
  have hc_ord : orderOf c = 5 := by
    rcases Nat.prime_five.eq_one_or_self_of_dvd (orderOf c)
        (orderOf_dvd_of_pow_eq_one hc_pow) with h1 | h5
    · exfalso
      have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
      have hne : finRotate 5 ≠ (1 : Equiv.Perm (Fin 5)) := by decide
      exact hne (congrArg Subtype.val hc1)
    · exact h5
  let K : Subgroup A5 := Subgroup.zpowers c
  have hcardK : Nat.card K = 5 := (Nat.card_zpowers c).trans hc_ord
  have hidxK : K.index = 12 := by
    have hmul := Subgroup.card_mul_index K
    rw [hcardK, hcardA5] at hmul
    omega
  have hfinQ : Fintype (A5 ⧸ K) := Fintype.ofFinite (A5 ⧸ K)
  let e : (A5 ⧸ K) ≃ Fin 12 :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      show Nat.card (A5 ⧸ K) = 12 from hidxK, Nat.card_fin])
  let φ : A5 →* Equiv.Perm (A5 ⧸ K) := MulAction.toPermHom A5 (A5 ⧸ K)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hker_le : φ.ker ≤ K := by
      intro a ha
      rw [MonoidHom.mem_ker] at ha
      have h1 : φ a ((1 : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) := by
        rw [ha, Equiv.Perm.one_apply]
      change ((a * 1 : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) at h1
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at h1
      exact h1
    have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
    rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with hbot | htop
    · exact hbot
    · exfalso
      have hle : Nat.card A5 ≤ Nat.card K := by
        have htop_le : (⊤ : Subgroup A5) ≤ K := htop ▸ hker_le
        simpa using Subgroup.card_le_of_le htop_le
      omega
  let w_perm : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
  have hw_mem : w_perm ∈ A5 := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let w : A5 := ⟨w_perm, hw_mem⟩
  have hw_sq : w * w = 1 := Subtype.ext (by change w_perm * w_perm = 1; decide)
  have hw_conj : w * c * w⁻¹ = c⁻¹ :=
    Subtype.ext (by change w_perm * finRotate 5 * w_perm⁻¹ = (finRotate 5)⁻¹; decide)
  have hw_not_mem : w ∉ K := by
    intro hwK
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hwK
    have hnn : 0 ≤ j % 5 := Int.emod_nonneg j (by decide)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j % 5 :=
      ⟨(j % 5).toNat, Int.toNat_of_nonneg hnn⟩
    have hj_mod : c ^ k = w := by
      have hmod : j = 5 * (j / 5) + j % 5 := (Int.mul_ediv_add_emod j 5).symm
      have hc5 : c ^ (5 : ℤ) = 1 := hc_pow
      have hkp : c ^ (j % 5) = c ^ k := by rw [← hk, zpow_natCast]
      rw [hmod, zpow_add, zpow_mul, hc5, one_zpow, one_mul, hkp] at hj
      exact hj
    have hk_lt : k < 5 := by
      have hlt : j % 5 < 5 := Int.emod_lt_of_pos j (by decide)
      omega
    have hdec : ∀ m : Fin 5, finRotate 5 ^ (m : ℕ) ≠ w_perm := by decide
    exact hdec ⟨k, hk_lt⟩ (congrArg Subtype.val hj_mod)
  have hw_norm : ∀ x ∈ K, w⁻¹ * x * w ∈ K := by
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw_sq
    have hconj : w⁻¹ * c ^ j * w = c ^ (-j) := by
      calc w⁻¹ * c ^ j * w
        _ = w * c ^ j * w⁻¹ := by rw [hinv]
        _ = (w * c * w⁻¹) ^ j := by simp
        _ = (c⁻¹) ^ j := by rw [hw_conj]
        _ = (c ^ j)⁻¹ := by rw [inv_zpow]
        _ = c ^ (-j) := by rw [← zpow_neg]
    rw [hconj]
    exact Subgroup.zpow_mem_zpowers c (-j)
  let τ_fun : (A5 ⧸ K) → (A5 ⧸ K) :=
    Quotient.lift (fun g : A5 ↦ (g * w : A5 ⧸ K)) fun g₁ g₂ h12 ↦ by
      have hrel : g₁⁻¹ * g₂ ∈ K := (QuotientGroup.leftRel_apply).mp h12
      apply Quotient.sound
      change (QuotientGroup.leftRel K) (g₁ * w) (g₂ * w)
      rw [QuotientGroup.leftRel_apply]
      have hid : (g₁ * w)⁻¹ * (g₂ * w) = w⁻¹ * (g₁⁻¹ * g₂) * w := by group
      rw [hid]
      exact hw_norm (g₁⁻¹ * g₂) hrel
  have hτ_invol : Function.Involutive τ_fun := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      change ((g * w) * w : A5 ⧸ K) = (g : A5 ⧸ K)
      rw [mul_assoc, hw_sq, mul_one]
  let τ : Equiv.Perm (A5 ⧸ K) :=
    { toFun := τ_fun
      invFun := τ_fun
      left_inv := hτ_invol
      right_inv := hτ_invol }
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have hq1 : τ ((1 : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) := by
      rw [h1, Equiv.Perm.one_apply]
    change ((1 * w : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) at hq1
    rw [one_mul, QuotientGroup.eq, mul_one, inv_mem_iff] at hq1
    exact hw_not_mem hq1
  have hφ_comm : ∀ a : A5, φ a * τ = τ * φ a := by
    intro a
    ext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change ((a * (g * w) : A5) : A5 ⧸ K) = (((a * g) * w : A5) : A5 ⧸ K)
      rw [mul_assoc]
  let ψ : A5 →* Equiv.Perm (Fin 12) :=
    { toFun := fun a ↦ e.permCongr (φ a)
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by simp [Equiv.permCongr_mul] }
  have hψ_inj : Function.Injective ψ :=
    e.permCongr.injective.comp hφ_inj
  have hψ_trans : MulAction.IsPretransitive ψ.range (Fin 12) := by
    refine ⟨fun i j ↦ ?_⟩
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A5 (e.symm i) (e.symm j)
    refine ⟨⟨ψ a, ⟨a, rfl⟩⟩, ?_⟩
    change ψ a i = j
    have ha' : φ a (e.symm i) = e.symm j := ha
    change e.permCongr (φ a) i = j
    rw [Equiv.permCongr_apply, ha', e.apply_symm_apply]
  let τ₀ : Equiv.Perm (Fin 12) := e.permCongr τ
  have hτ₀_ne : τ₀ ≠ 1 := by
    intro h1
    apply hτ_ne
    apply e.permCongr.injective
    ext x
    simp [τ₀, h1]
  have hτ₀_sq : τ₀ ^ 2 = 1 := by
    have hτ2 : τ * τ = 1 := Equiv.ext fun q ↦ hτ_invol q
    change e.permCongr τ * e.permCongr τ = 1
    rw [← Equiv.permCongr_mul, hτ2]
    ext x
    simp
  have hψ_comm : ∀ a : A5, ψ a * τ₀ = τ₀ * ψ a := by
    intro a
    change e.permCongr (φ a) * e.permCongr τ = e.permCongr τ * e.permCongr (φ a)
    rw [← Equiv.permCongr_mul, ← Equiv.permCongr_mul, hφ_comm a]
  exact ⟨ψ, τ₀, hψ_inj, hψ_trans, hτ₀_ne, hτ₀_sq, hψ_comm⟩

/-- Counterexample in composite degree `q = 12` and prime `p = 3`: there exist
`G ≤ Equiv.Perm (Fin 12)` and normal subgroups `H, N ⊴ G` with `IsSimpleGroup H`,
`MulAction.IsPretransitive H (Fin 12)`, `¬ 3 ∣ H.index`, `3 ∣ N.index`, `N ≠ ⊥`, and
`¬ H ≤ N`. -/
theorem counterexample_contain_composite_degree :
    ¬ Nat.Prime 12 ∧ Nat.Prime 3 ∧
      ∃ (G : Subgroup (Equiv.Perm (Fin 12))) (H N : Subgroup G)
        (_ : H.Normal) (_ : N.Normal),
        IsSimpleGroup H ∧ MulAction.IsPretransitive H (Fin 12) ∧
        ¬ 3 ∣ H.index ∧ 3 ∣ N.index ∧ N ≠ ⊥ ∧ ¬ H ≤ N := by
  refine ⟨by decide, Nat.prime_three, ?_⟩
  obtain ⟨ψ, τ₀, hψ_inj, hψ_trans, hτ₀_ne, hτ₀_sq, hψ_comm⟩ :=
    exists_a5_commuting_involution_fin12
  have hA5_simp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := card_alternatingGroup_five
  have hτ₀_ord : orderOf τ₀ = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd (orderOf τ₀)
        (orderOf_dvd_of_pow_eq_one hτ₀_sq) with h1 | h2
    · exact (hτ₀_ne (orderOf_eq_one_iff.mp h1)).elim
    · exact h2
  have hcomm_sub : ∀ x ∈ ψ.range, ∀ y ∈ Subgroup.zpowers τ₀, Commute x y := by
    rintro x ⟨a, rfl⟩ y ⟨k, rfl⟩
    exact Commute.zpow_right (hψ_comm a) k
  let G : Subgroup (Equiv.Perm (Fin 12)) := ψ.range ⊔ Subgroup.zpowers τ₀
  let H : Subgroup G := ψ.range.subgroupOf G
  let N : Subgroup G := (Subgroup.zpowers τ₀).subgroupOf G
  have hG_norm_H : G ≤ Subgroup.normalizer ψ.range := by
    refine sup_le Subgroup.le_normalizer fun y hy ↦ ?_
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hcomm : y * x = x * y := (hcomm_sub x hx y hy).symm
      rwa [hcomm, mul_inv_cancel_right]
    · have hcomm : (y * x * y⁻¹) * y = y * (y * x * y⁻¹) :=
        hcomm_sub (y * x * y⁻¹) hx y hy
      have hyx : y * x = y * (y * x * y⁻¹) := by simpa [mul_assoc] using hcomm
      have hxy : x = y * x * y⁻¹ := mul_left_cancel hyx
      rwa [hxy]
  have hG_norm_N : G ≤ Subgroup.normalizer (Subgroup.zpowers τ₀) := by
    refine sup_le (fun x hx ↦ ?_) Subgroup.le_normalizer
    rw [Subgroup.mem_normalizer_iff]
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hcomm : x * y = y * x := hcomm_sub x hx y hy
      rwa [hcomm, mul_inv_cancel_right]
    · have hcomm : x * (x * y * x⁻¹) = (x * y * x⁻¹) * x :=
        hcomm_sub x hx (x * y * x⁻¹) hy
      have hxy : x * y = x * (x * y * x⁻¹) := by simpa [mul_assoc] using hcomm.symm
      have hyx : y = x * y * x⁻¹ := mul_left_cancel hxy
      rwa [hyx]
  have hH_norm : H.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact (Subgroup.mem_normalizer_iff.mp (hG_norm_H g.2) n).mp hn
  have hN_norm : N.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact (Subgroup.mem_normalizer_iff.mp (hG_norm_N g.2) n).mp hn
  have hH_simp : IsSimpleGroup H := by
    have e1 : alternatingGroup (Fin 5) ≃* ψ.range := MonoidHom.ofInjective hψ_inj
    have e2 : H ≃* ψ.range := Subgroup.subgroupOfEquivOfLe le_sup_left
    exact (e2.trans e1.symm).isSimpleGroup
  have hH_trans : MulAction.IsPretransitive H (Fin 12) := by
    refine ⟨fun i j ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, hij⟩ := MulAction.exists_smul_eq ψ.range i j
    exact ⟨⟨⟨x, (le_sup_left : ψ.range ≤ G) hx⟩, hx⟩, hij⟩
  have hcardH : Nat.card H = 60 := by
    have e1 : alternatingGroup (Fin 5) ≃* ψ.range := MonoidHom.ofInjective hψ_inj
    have e2 : H ≃* ψ.range := Subgroup.subgroupOfEquivOfLe le_sup_left
    rw [Nat.card_congr (e2.trans e1.symm).toEquiv, hcardA5]
  have hcardN : Nat.card N = 2 := by
    have eN : N ≃* Subgroup.zpowers τ₀ := Subgroup.subgroupOfEquivOfLe le_sup_right
    rw [Nat.card_congr eN.toEquiv, Nat.card_zpowers, hτ₀_ord]
  have hdisj : Disjoint ψ.range (Subgroup.zpowers τ₀) := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    have hx_cent : (⟨x, hx.1⟩ : ψ.range) ∈ Subgroup.center ψ.range := by
      rw [Subgroup.mem_center_iff]
      rintro ⟨y, hy⟩
      exact Subtype.ext (hcomm_sub y hy x hx.2)
    have hcenter_ne_top : Subgroup.center ψ.range ≠ ⊤ := by
      intro htop
      have hcomm_all : ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by
        intro a b
        have ha : (⟨ψ a, ⟨a, rfl⟩⟩ : ψ.range) ∈ Subgroup.center ψ.range :=
          htop ▸ Subgroup.mem_top _
        have hab :=
          (Subtype.ext_iff.mp ((Subgroup.mem_center_iff.mp ha) ⟨ψ b, ⟨b, rfl⟩⟩)).symm
        exact hψ_inj (by simpa [map_mul] using hab)
      have ha_mem : finRotate 5 ∈ alternatingGroup (Fin 5) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        decide
      have hb_mem : Equiv.swap 0 1 * Equiv.swap 2 3 ∈ alternatingGroup (Fin 5) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        decide
      have hne : (⟨finRotate 5, ha_mem⟩ : alternatingGroup (Fin 5)) *
          ⟨Equiv.swap 0 1 * Equiv.swap 2 3, hb_mem⟩ ≠
          ⟨Equiv.swap 0 1 * Equiv.swap 2 3, hb_mem⟩ * ⟨finRotate 5, ha_mem⟩ := by
        intro heq
        have heq' : finRotate 5 * (Equiv.swap 0 1 * Equiv.swap 2 3) =
            (Equiv.swap 0 1 * Equiv.swap 2 3) * finRotate 5 := congrArg Subtype.val heq
        exact absurd heq' (by decide)
      exact hne (hcomm_all _ _)
    have hcenter_bot : Subgroup.center ψ.range = ⊥ :=
      (@Subgroup.Normal.eq_bot_or_eq_top _ _
        (@MulEquiv.isSimpleGroup _ _ _ _ hA5_simp (MonoidHom.ofInjective hψ_inj).symm)
        (Subgroup.center ψ.range) inferInstance).resolve_right hcenter_ne_top
    rw [hcenter_bot, Subgroup.mem_bot] at hx_cent
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx_cent)
  have hcardG : Nat.card G = 120 := by
    have hmul : (ψ.range : Set (Equiv.Perm (Fin 12))) *
        (Subgroup.zpowers τ₀ : Set (Equiv.Perm (Fin 12))) = (G : Set (Equiv.Perm (Fin 12))) :=
      (Subgroup.coe_mul_of_right_le_normalizer_left ψ.range (Subgroup.zpowers τ₀)
        (le_trans le_sup_right hG_norm_H)).symm
    let H' : Subgroup G := H
    let N' : Subgroup G := N
    have hdisj' : Disjoint H' N' := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hx
      have hxbot : (x : Equiv.Perm (Fin 12)) ∈ ψ.range ⊓ Subgroup.zpowers τ₀ := ⟨hx.1, hx.2⟩
      rw [hdisj.eq_bot, Subgroup.mem_bot] at hxbot
      exact Subtype.ext hxbot
    have hmul' : (H' : Set G) * (N' : Set G) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
      have hxG : (x : Equiv.Perm (Fin 12)) ∈ (G : Set (Equiv.Perm (Fin 12))) := x.2
      rw [← hmul] at hxG
      obtain ⟨a, ha, b, hb, hab⟩ := hxG
      exact ⟨⟨a, (le_sup_left : ψ.range ≤ G) ha⟩, ha,
        ⟨b, (le_sup_right : Subgroup.zpowers τ₀ ≤ G) hb⟩, hb, Subtype.ext hab⟩
    have hcomp : Subgroup.IsComplement' H' N' :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj' hmul'
    rw [← hcomp.card_mul_card, hcardH, hcardN]
  have hH_idx : H.index = 2 := by
    have hmul := H.index_mul_card
    rw [hcardH, hcardG] at hmul
    omega
  have hN_idx : N.index = 60 := by
    have hmul := N.index_mul_card
    rw [hcardN, hcardG] at hmul
    omega
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have hmem : (⟨τ₀, (le_sup_right : Subgroup.zpowers τ₀ ≤ G)
        (Subgroup.mem_zpowers τ₀)⟩ : G) ∈ N :=
      Subgroup.mem_zpowers τ₀
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hτ₀_ne (congrArg Subtype.val hmem)
  have hnot_le : ¬ H ≤ N := by
    intro hle
    have hcard_le := Subgroup.card_le_of_le hle
    omega
  refine ⟨G, H, N, hH_norm, hN_norm, hH_simp, hH_trans, ?_, ?_, hN_ne, hnot_le⟩
  · rw [hH_idx]
    decide
  · rw [hN_idx]
    decide

/-! ### Erratum 4: Prime-Degree Index Divisibility With `S_p` Instead of `S_q` -/

/-- Counterexample when the permutation degree is `p` instead of `q`: for primes `p = 3 < q = 5`
(with `¬ 3 ∣ 5 - 1`), the full symmetric group `A = ⊤ ≤ Equiv.Perm (Fin 3)` acts pretransitively
on `Fin 3` and its trivial normal subgroup `B = ⊥ ⊴ A` satisfies `3 ∣ B.index` (`B.index = 6`),
yet `¬ 5 ∣ B.index`. -/
theorem counterexample_lemma_pq_perm_prime :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 < 5 ∧ ¬ 3 ∣ (5 - 1) ∧
      ∃ (A : Subgroup (Equiv.Perm (Fin 3))) (B : Subgroup A) (_ : B.Normal),
        MulAction.IsPretransitive A (Fin 3) ∧
        3 ∣ B.index ∧ ¬ 5 ∣ B.index := by
  refine ⟨Nat.prime_three, Nat.prime_five, by decide, by decide, ?_⟩
  let A : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  let B : Subgroup A := ⊥
  have hB_norm : B.Normal := inferInstance
  have hA_trans : MulAction.IsPretransitive A (Fin 3) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hB_idx : B.index = 6 := by
    dsimp only [B, A]
    have eTop : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃* Equiv.Perm (Fin 3) := Subgroup.topEquiv
    rw [Subgroup.index_bot, Nat.card_congr eTop.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  refine ⟨A, B, hB_norm, hA_trans, ?_, ?_⟩
  · rw [hB_idx]
    decide
  · rw [hB_idx]
    decide

/-! ### Erratum 5: Product-of-Projections Index Formula -/

private lemma perm_fin3_normal_index_ne_three (M : Subgroup (Equiv.Perm (Fin 3))) [M.Normal] :
    M.index ≠ 3 := by
  intro hidx
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hcardM : Nat.card M = 2 := by
    have hmul := M.index_mul_card
    rw [hidx, hcardS3] at hmul
    omega
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hcardM
    omega
  obtain ⟨⟨x, hxM⟩, hx1_sub⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := M)).mp hM_ne_bot
  have hx1 : x ≠ 1 := fun h ↦ hx1_sub (Subtype.ext h)
  have hx_sq : x ^ 2 = 1 := by
    have hdvd : orderOf x ∣ 2 := by
      simpa [hcardM] using Subgroup.orderOf_dvd_natCard M hxM
    rcases Nat.prime_two.eq_one_or_self_of_dvd (orderOf x) hdvd with h1 | h2
    · exact (hx1 (orderOf_eq_one_iff.mp h1)).elim
    · rw [← h2, pow_orderOf_eq_one]
  have hconj_eq : ∀ c : Equiv.Perm (Fin 3), c * x * c⁻¹ = x := by
    intro c
    have hcM : c * x * c⁻¹ ∈ M := ‹M.Normal›.conj_mem x hxM c
    have hle : Subgroup.zpowers x ≤ M := Subgroup.zpowers_le.mpr hxM
    have hord_x : orderOf x = 2 := by
      rcases Nat.prime_two.eq_one_or_self_of_dvd (orderOf x)
          (orderOf_dvd_of_pow_eq_one hx_sq) with h1 | h2
      · exact (hx1 (orderOf_eq_one_iff.mp h1)).elim
      · exact h2
    have heq_sub : Subgroup.zpowers x = M := by
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [Nat.card_zpowers, hord_x, hcardM]
    have hmem_zp : c * x * c⁻¹ ∈ Subgroup.zpowers x := heq_sub ▸ hcM
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem_zp
    have hmod : j = 2 * (j / 2) + j % 2 := (Int.mul_ediv_add_emod j 2).symm
    have hnn : 0 ≤ j % 2 := Int.emod_nonneg j (by decide)
    have hlt : j % 2 < 2 := Int.emod_lt_of_pos j (by decide)
    have hx2z : x ^ (2 : ℤ) = 1 := hx_sq
    have hj_pow : x ^ j = x ^ (j % 2).toNat := by
      have hk : ((j % 2).toNat : ℤ) = j % 2 := Int.toNat_of_nonneg hnn
      calc
        x ^ j = x ^ (2 * (j / 2) + j % 2) := by conv_lhs => rw [hmod]
        _ = (x ^ (2 : ℤ)) ^ (j / 2) * x ^ (j % 2) := by rw [zpow_add, zpow_mul]
        _ = x ^ (j % 2) := by rw [hx2z, one_zpow, one_mul]
        _ = x ^ (j % 2).toNat := by conv_lhs => rw [← hk, zpow_natCast]
    rw [hj_pow] at hj
    have htoNat : (j % 2).toNat = 0 ∨ (j % 2).toNat = 1 := by omega
    rcases htoNat with h0 | h1
    · rw [h0, pow_zero] at hj
      have hx1' : x = 1 := by
        calc
          x = c⁻¹ * (c * x * c⁻¹) * c := by group
          _ = c⁻¹ * 1 * c := by rw [← hj]
          _ = 1 := by group
      exact (hx1 hx1').elim
    · rw [h1, pow_one] at hj
      exact hj.symm
  have hdec : ∀ y : Equiv.Perm (Fin 3),
      y ≠ 1 → y ^ 2 = 1 → ¬ ∀ c : Equiv.Perm (Fin 3), c * y * c⁻¹ = y := by decide
  exact hdec x hx1 hx_sq hconj_eq

/-- Counterexample to the unrepaired product-of-projections index formula: for
`G₁ = G₂ = Equiv.Perm (Fin 3)`, `A = {(σ, τ) | sign σ = sign τ}`, and `B = ⊥ ⊴ A`, we have
`B.index = 18`, while for any normal subgroups `M₁ ⊴ A.map π₁` and `M₂ ⊴ A.map π₂`,
`M₁.index * M₂.index ≠ 18`. -/
theorem counterexample_product_index_projections :
    let G : Fin 2 → Type := fun _ ↦ Equiv.Perm (Fin 3)
    ∃ (A : Subgroup (∀ i : Fin 2, G i)) (B : Subgroup A) (_ : B.Normal),
      B.index = 18 ∧
      ∀ (M₁ : Subgroup (A.map (Pi.evalMonoidHom G 0)))
        (M₂ : Subgroup (A.map (Pi.evalMonoidHom G 1)))
        (_ : M₁.Normal) (_ : M₂.Normal),
        M₁.index * M₂.index ≠ 18 := by
  let G : Fin 2 → Type := fun _ ↦ Equiv.Perm (Fin 3)
  let A : Subgroup (∀ i : Fin 2, G i) :=
    { carrier := {x | Equiv.Perm.sign (x 0) = Equiv.Perm.sign (x 1)}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq, Pi.mul_apply, map_mul] at hx hy ⊢
        rw [hx, hy]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq, Pi.inv_apply, map_inv] at hx ⊢
        rw [hx] }
  let B : Subgroup A := ⊥
  have hB_norm : B.Normal := inferInstance
  have hcardA : Nat.card A = 18 := by
    let φ : (∀ i : Fin 2, G i) →* ℤˣ :=
      { toFun := fun x ↦ Equiv.Perm.sign (x 0) * (Equiv.Perm.sign (x 1))⁻¹
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [Pi.mul_apply, map_mul, mul_inv]
          ac_rfl }
    have hker : φ.ker = A := by
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_mk]
      change Equiv.Perm.sign (x 0) * (Equiv.Perm.sign (x 1))⁻¹ = 1 ↔
        Equiv.Perm.sign (x 0) = Equiv.Perm.sign (x 1)
      rw [mul_inv_eq_one]
    have hrange : φ.range = ⊤ := by
      rw [eq_top_iff]
      intro u _
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one φ⟩
      · refine ⟨![Equiv.swap 0 1, 1], ?_⟩
        change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) *
          (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)))⁻¹ = -1
        rw [Equiv.Perm.sign_swap (by decide), map_one, inv_one, mul_one]
    have hcard_range : Nat.card φ.range = 2 := by
      rw [hrange, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup ℤˣ) ≃* ℤˣ).toEquiv,
        Nat.card_eq_fintype_card]
      decide
    have hidxA : A.index = 2 := by
      rw [← hker, Subgroup.index_ker, hcard_range]
    have hmul := A.card_mul_index
    rw [hidxA] at hmul
    have hcard_prod : Nat.card (∀ i : Fin 2, G i) = 36 := by
      rw [Nat.card_pi, Fin.prod_univ_two]
      have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
        rw [Nat.card_perm, Nat.card_fin]
        decide
      change Nat.card (Equiv.Perm (Fin 3)) * Nat.card (Equiv.Perm (Fin 3)) = 36
      rw [hcardS3]
    rw [hcard_prod] at hmul
    omega
  have hB_idx : B.index = 18 := by
    dsimp only [B]
    rw [Subgroup.index_bot, hcardA]
  have hmap_top : ∀ i : Fin 2, A.map (Pi.evalMonoidHom G i) = ⊤ := by
    intro i
    rw [eq_top_iff]
    intro σ _
    exact ⟨fun _ ↦ σ, rfl, rfl⟩
  have hidx_cases : ∀ (i : Fin 2) (M : Subgroup (A.map (Pi.evalMonoidHom G i))) [M.Normal],
      M.index = 1 ∨ M.index = 2 ∨ M.index = 6 := by
    intro i M _
    let eTop : A.map (Pi.evalMonoidHom G i) ≃* Equiv.Perm (Fin 3) :=
      (MulEquiv.subgroupCongr (hmap_top i)).trans Subgroup.topEquiv
    let M' : Subgroup (Equiv.Perm (Fin 3)) := M.map eTop.toMonoidHom
    have hM'_norm : M'.Normal := Subgroup.Normal.map ‹M.Normal› eTop.toMonoidHom eTop.surjective
    have hidx_eq : M.index = M'.index := (Subgroup.index_map_equiv M eTop).symm
    have hne3 : M.index ≠ 3 := hidx_eq ▸ perm_fin3_normal_index_ne_three M'
    have hdvd6 : M.index ∣ 6 := by
      have hmul := M.index_mul_card
      have hcard_map : Nat.card (A.map (Pi.evalMonoidHom G i)) = 6 := by
        rw [Nat.card_congr eTop.toEquiv, Nat.card_perm, Nat.card_fin]
        decide
      rw [hcard_map] at hmul
      exact ⟨Nat.card M, hmul.symm⟩
    have hle6 : M.index ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    generalize M.index = idx at hne3 hdvd6 hle6 ⊢
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hdvd6
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (hne3 rfl).elim
    · norm_num at hdvd6
    · norm_num at hdvd6
    · exact Or.inr (Or.inr rfl)
  refine ⟨A, B, hB_norm, hB_idx, fun M₁ M₂ hM₁ hM₂ hprod ↦ ?_⟩
  rcases hidx_cases 0 M₁ with h1 | h1 | h1 <;>
    rcases hidx_cases 1 M₂ with h2 | h2 | h2 <;>
    · rw [h1, h2] at hprod
      contradiction

end Papers.arxiv_2311_11497
