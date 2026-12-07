module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16224.FuchsMatrixGroups

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Fuchs–Corner Strongly Irreducible vs. Irreducible Example (Subsection 2.1)

This module formalizes Example 2.16 in Chekhlov and Danchev (`arXiv:2307.16224v1`,
`main.tex:397-401`) built on Fuchs–Corner $p$-adic matrix groups (`FuchsMatrixGroups.lean`):

- **Strongly irreducible, not irreducible**: defines `IsIrreducible` (absence of proper nonzero
  pure fully invariant subgroups) and proves that `FuchsMatrixGroup p 1 s π` ($s \ge 1$) is
  strongly irreducible (`isStronglyIrreducible_fuchsMatrixGroup_one`) yet not irreducible
  (`not_isIrreducible_fuchsMatrixGroup_one`), yielding a witness of every rational rank $n \ge 2$
  (`exists_isStronglyIrreducible_not_isIrreducible`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.1, Example 2.16 (`main.tex:397-401`): `IsIrreducible`, `isIrreducible_def`,
    `isStronglyIrreducible_fuchsMatrixGroup_one`, `not_isIrreducible_fuchsMatrixGroup_one`,
    `exists_isStronglyIrreducible_not_isIrreducible`

## Formalization Notes

None (see `README.md#formalization-notes` for Subsection 2.1 discrepancies in later examples).
-/

open scoped DirectSum TensorProduct

public section

namespace Papers.arxiv_2307_16224

section Helpers

private lemma isAddTorsionFree_subtype {G : Type*} [AddCommGroup G] [hG : IsAddTorsionFree G]
    (H : AddSubgroup G) : IsAddTorsionFree H :=
  ⟨fun _ hn _ _ _ hab ↦ Subtype.ext
    (hG.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg Subtype.val hab))⟩

private lemma isAddTorsionFree_directSum {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (htf : ∀ i, IsAddTorsionFree (A i)) :
    IsAddTorsionFree (⨁ i, A i) := by
  refine ⟨fun _ hn _ _ _ hab ↦ ?_⟩; ext i
  have hi := congrArg (fun x : ⨁ j, A j ↦ x i) hab
  simp only [DirectSum.smul_apply] at hi
  exact (htf i).eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hi

private lemma exists_mem_ne_zero_of_ne_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (h : H ≠ ⊥) : ∃ x ∈ H, x ≠ 0 := by
  by_contra hno; push Not at hno; exact h (eq_bot_iff.mpr fun x hx ↦ hno x hx)

private lemma zmultiples_eq_of_nonzero_subgroup_int {K : AddSubgroup ℤ} (hK : K ≠ ⊥) :
    ∃ d : ℤ, 0 < d ∧ K = AddSubgroup.zmultiples d := by
  have : IsAddCyclic K := AddSubgroup.isAddCyclic K
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := K)
  have hg0 : g.1 ≠ 0 := fun h0 ↦ hK (eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    simpa [h0] using (congrArg Subtype.val hm).symm)
  let d : ℤ := (g.1.natAbs : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hg0)
  have hd_mem : d ∈ K := by
    rcases Int.natAbs_eq g.1 with h | h <;>
      [exact (show d = g.1 from h.symm) ▸ g.2;
       exact (show d = -g.1 by linarith) ▸ K.neg_mem g.2]
  refine ⟨d, hd_pos, le_antisymm (fun z hz ↦ ?_) (AddSubgroup.zmultiples_le.mpr hd_mem)⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨z, hz⟩)
  have hmz : m • g.1 = z := by simpa using congrArg Subtype.val hm
  rcases Int.natAbs_eq g.1 with h | h
  · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [← hmz, h]⟩
  · refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩
    rw [← hmz, zsmul_eq_mul, zsmul_eq_mul, h]
    dsimp [d]
    ring

private lemma ratRank_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    AddCommGroup.ratRank G = AddCommGroup.ratRank H := by
  rw [AddCommGroup.ratRank_def, AddCommGroup.ratRank_def]
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    e.toIntLinearEquiv).finrank_eq

private lemma exists_intCast_of_mem_invPrime_of_norm_le_one (p : ℕ) [hp : Fact p.Prime]
    {q : ℚ} (hq1 : q ∈ Rat.addSubgroupInvPrime p) (hq2 : ‖(q : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, q = z := by
  obtain ⟨a, n, rfl⟩ := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.1).mp hq1
  have hpq : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.1.ne_zero)
  have hpp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.1.ne_zero)
  have ha_norm : ‖(a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    rw [PadicInt.norm_intCast_eq_padic_norm,
      show (a : ℚ_[p]) = (((a : ℚ) / (p : ℚ) ^ n : ℚ) : ℚ_[p]) * (p : ℚ_[p]) ^ n by
        push_cast; rw [div_mul_cancel₀ _ hpp],
      norm_mul, norm_pow, Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by positivity) n)) hq2
  obtain ⟨z, hz⟩ := (PadicInt.norm_int_le_pow_iff_dvd).mp ha_norm
  exact ⟨z, by rw [hz]; push_cast; rw [mul_div_cancel_left₀ _ hpq]⟩

private lemma padic_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (I : Finset ι)
    (f : ι → ℚ_[p]) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ I, ‖f i‖ ≤ C) :
    ‖∑ i ∈ I, f i‖ ≤ C := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hC
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_insert_self a I))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

end Helpers

section StronglyIrreducibleNotIrreducible

/-- A non-zero torsion-free group $G$ is *irreducible* (`main.tex:397-401`) if it has no proper
non-zero pure fully invariant subgroups. -/
def IsIrreducible (G : Type*) [AddCommGroup G] : Prop :=
  Nontrivial G ∧ IsAddTorsionFree G ∧
    ∀ F : AddSubgroup G, IsPureSubgroup F → IsFullyInvariant F → F = ⊥ ∨ F = ⊤

/-- Definitional characterization of `IsIrreducible`. -/
theorem isIrreducible_def (G : Type*) [AddCommGroup G] :
    IsIrreducible G ↔ Nontrivial G ∧ IsAddTorsionFree G ∧
      ∀ F : AddSubgroup G, IsPureSubgroup F → IsFullyInvariant F → F = ⊥ ∨ F = ⊤ :=
  Iff.rfl

private lemma exists_int_linear_vanishing_of_proper_subspace (n : ℕ)
    {V : Submodule ℚ (Fin n → ℚ)} (hV : V ≠ ⊤) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ ∀ v ∈ V, ∑ k : Fin n, (c k : ℚ) * v k = 0 := by
  classical
  have hnt : Nontrivial ((Fin n → ℚ) ⧸ V) := Submodule.Quotient.nontrivial_iff.mpr hV
  let b := Module.Basis.ofVectorSpace ℚ ((Fin n → ℚ) ⧸ V)
  obtain ⟨w, hw0⟩ := exists_ne (0 : (Fin n → ℚ) ⧸ V)
  obtain ⟨i, hi⟩ : ∃ i, b.coord i w ≠ 0 := by
    by_contra hno; push Not at hno
    exact hw0 (b.ext_elem fun i ↦ by simpa [Module.Basis.coord_apply] using hno i)
  let ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ := (b.coord i).comp V.mkQ
  have hℓ_ne : ∃ k : Fin n, ℓ (stdBasis n k) ≠ 0 := by
    by_contra hno; push Not at hno
    obtain ⟨x, rfl⟩ := V.mkQ_surjective w
    have hx : x = ∑ k : Fin n, x k • stdBasis n k := by
      ext j; simp [stdBasis_apply]
    have h0 : ℓ x = 0 := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hno k, smul_zero]
    exact hi h0
  let D : ℕ := ∏ k : Fin n, (ℓ (stdBasis n k)).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (ℓ (stdBasis n k)).den_pos
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let c : Fin n → ℤ := fun k ↦ ((D : ℚ) * ℓ (stdBasis n k)).num
  have hc_eq : ∀ k : Fin n, (c k : ℚ) = (D : ℚ) * ℓ (stdBasis n k) := fun k ↦ by
    let q := ℓ (stdBasis n k)
    have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    obtain ⟨m, hm⟩ := hdvd
    have hmul : (D : ℚ) * q = ((m : ℤ) * q.num : ℤ) := by
      calc (D : ℚ) * q = (q.den : ℚ) * (m : ℚ) * q := by rw [hm]; push_cast; rfl
        _ = (m : ℚ) * (q * (q.den : ℚ)) := by ring
        _ = (m : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℤ) * q.num : ℤ) := by push_cast; rfl
    dsimp [c]; rw [hmul, Rat.num_intCast]
  refine ⟨c, ?_, fun v hv ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hℓ_ne
    intro hc0
    have h0 : (c k : ℚ) = 0 := by rw [hc0]; simp
    rw [hc_eq k] at h0
    exact (mul_ne_zero hDq hk) h0
  · have hsum_v : v = ∑ k : Fin n, v k • stdBasis n k := by
      ext j; simp [stdBasis_apply]
    have hℓv : ℓ v = 0 := by
      change (b.coord i) (V.mkQ v) = 0
      rw [V.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv, map_zero]
    have hsum_eq : ∑ k : Fin n, (c k : ℚ) * v k = (D : ℚ) * ℓ v := by
      calc ∑ k : Fin n, (c k : ℚ) * v k
          = ∑ k : Fin n, (D : ℚ) * (v k * ℓ (stdBasis n k)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hc_eq k]; ring
        _ = (D : ℚ) * ∑ k : Fin n, v k * ℓ (stdBasis n k) := by rw [← Finset.mul_sum]
        _ = (D : ℚ) * ℓ v := by
              congr 1; conv_rhs => rw [hsum_v, map_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hsum_eq, hℓv, mul_zero]

/-- Example (`main.tex:397-401`): for every prime $p$ and $s \in \mathbb{N}$ with algebraically
independent entries $\pi : \mathrm{Fin}\,1 \to \mathrm{Fin}\,s \to \mathbb{Z}_p$ over $\mathbb{Q}$,
the Fuchs–Corner group `FuchsMatrixGroup p 1 s π` is strongly irreducible
(`IsStronglyIrreducible`). -/
theorem isStronglyIrreducible_fuchsMatrixGroup_one (p : ℕ) [hp : Fact p.Prime] {s : ℕ}
    (π : Fin 1 → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[p]))) :
    IsStronglyIrreducible (FuchsMatrixGroup p 1 s π) := by
  classical
  let G := FuchsMatrixGroup p 1 s π
  have hnt : Nontrivial G :=
    ⟨⟨⟨stdBasis (1 + s) 0, stdBasis_mem_fuchsMatrixGroup p π 0⟩, 0, fun h0 ↦ by
      have := congrFun (congrArg Subtype.val h0) 0; simp at this⟩⟩
  refine ⟨hnt, inferInstance, fun S hSp hSsi ↦ ?_⟩
  by_cases hSb : S = ⊥
  · exact Or.inl hSb
  · right
    let V : Submodule ℚ (Fin (1 + s) → ℚ) :=
      Submodule.span ℚ ((fun g : G ↦ g.1) '' (S : Set G))
    by_cases hV : V = ⊤
    · let W : Submodule ℚ (Fin (1 + s) → ℚ) :=
        { carrier := {v : Fin (1 + s) → ℚ |
            ∃ (D : ℕ), 0 < D ∧ ∃ s₀ ∈ S, (D : ℚ) • v = s₀.1}
          zero_mem' := ⟨1, Nat.one_pos, 0, S.zero_mem, by simp⟩
          add_mem' := by
            rintro v₁ v₂ ⟨D₁, hD₁, s₁, hs₁, hv₁⟩ ⟨D₂, hD₂, s₂, hs₂, hv₂⟩
            refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂, (D₂ : ℤ) • s₁ + (D₁ : ℤ) • s₂,
              S.add_mem (S.zsmul_mem hs₁ _) (S.zsmul_mem hs₂ _), ?_⟩
            calc ((D₁ * D₂ : ℕ) : ℚ) • (v₁ + v₂)
                = (D₂ : ℚ) • ((D₁ : ℚ) • v₁) + (D₁ : ℚ) • ((D₂ : ℚ) • v₂) := by
                    push_cast; simp only [smul_add, mul_smul]
                    rw [smul_comm (D₁ : ℚ) (D₂ : ℚ) v₁]
              _ = (D₂ : ℚ) • s₁.1 + (D₁ : ℚ) • s₂.1 := by rw [hv₁, hv₂]
              _ = (((D₂ : ℤ) • s₁ + (D₁ : ℤ) • s₂ : G) : Fin (1 + s) → ℚ) := by
                    ext j; simp
          smul_mem' := by
            rintro q v ⟨D, hD, s₀, hs₀, hv⟩
            refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, q.num • s₀, S.zsmul_mem hs₀ _, ?_⟩
            have hq : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
            calc ((D * q.den : ℕ) : ℚ) • (q • v)
                = (q.den : ℚ) • ((D : ℚ) • (q • v)) := by push_cast; rw [mul_comm, mul_smul]
              _ = ((q.den : ℚ) * q) • ((D : ℚ) • v) := by rw [smul_comm (D : ℚ) q, mul_smul]
              _ = (q.num : ℚ) • s₀.1 := by rw [hq, hv]
              _ = (q.num • s₀).1 := by ext j; simp }
      have hVW : V ≤ W := Submodule.span_le.mpr fun v ⟨s₀, hs₀, hv⟩ ↦
        ⟨1, Nat.one_pos, s₀, hs₀, by simpa using hv.symm⟩
      rw [eq_top_iff]; intro g _
      obtain ⟨D, hD_pos, s₀, hs₀S, hDg⟩ := hVW (hV ▸ trivial : g.1 ∈ V)
      have hDg' : D • g = s₀ := Subtype.ext (funext fun j ↦ by
        simpa [nsmul_eq_mul] using congrFun hDg j)
      obtain ⟨w, hwS, hDw⟩ := hSp D hD_pos g (hDg'.symm ▸ hs₀S)
      have hwg := (inferInstance : IsAddTorsionFree G).eq_of_nsmul_eq_nsmul_of_addCommute
        hD_pos.ne' (AddCommute.all _ _) hDw
      exact hwg ▸ hwS
    · obtain ⟨c, hc0, hcv⟩ := exists_int_linear_vanishing_of_proper_subspace (1 + s) hV
      let δ : ℤ_[p] := (c (Fin.castAdd s 0) : ℤ_[p]) +
        ∑ j : Fin s, (c (Fin.natAdd 1 j) : ℤ_[p]) * π 0 j
      have hδ0 : δ ≠ 0 := fun h0 ↦ by
        let P : MvPolynomial (Fin 1 × Fin s) ℚ := MvPolynomial.C (c (Fin.castAdd s 0) : ℚ) +
          ∑ j : Fin s, MvPolynomial.C (c (Fin.natAdd 1 j) : ℚ) * MvPolynomial.X (0, j)
        have hP0 : MvPolynomial.aeval (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[p])) P = 0 := by
          simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            eq_ratCast, Rat.cast_intCast]
          simpa [δ] using congrArg ((↑) : ℤ_[p] → ℚ_[p]) h0
        have hPzero : P = 0 := (algebraicIndependent_iff_injective_aeval.mp hπ)
          (hP0.trans (map_zero _).symm)
        have hc_cast : c (Fin.castAdd s 0) = 0 := by
          have hl := congrArg (MvPolynomial.lcoeff ℚ 0) hPzero
          have hne : ∀ j : Fin s, Finsupp.single ((0 : Fin 1), j) 1 ≠ (0 : Fin 1 × Fin s →₀ ℕ) :=
            fun j h ↦ by have := congrArg (· ((0 : Fin 1), j)) h; simp at this
          simp only [P, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C,
            ↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne] at hl
          simpa using hl
        have hc_nat : ∀ j : Fin s, c (Fin.natAdd 1 j) = 0 := fun j ↦ by
          let m₀ : Fin 1 × Fin s →₀ ℕ := Finsupp.single ((0 : Fin 1), j) 1
          have hl := congrArg (MvPolynomial.lcoeff ℚ m₀) hPzero
          have hne0 : (0 : Fin 1 × Fin s →₀ ℕ) ≠ m₀ := fun h ↦ by
            have := congrArg (· ((0 : Fin 1), j)) h; simp [m₀] at this
          simp only [P, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C,
            hne0, ↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, zero_add] at hl
          rw [Finset.sum_eq_single j] at hl
          · simpa [m₀] using hl
          · intro j' _ hne
            have hne' : Finsupp.single ((0 : Fin 1), j') 1 ≠ m₀ := fun h ↦
              absurd (congrArg (· ((0 : Fin 1), j')) h) (by simp [m₀, hne.symm])
            simp [hne']
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact hc0 (funext (Fin.addCases (fun i ↦ (Subsingleton.elim i 0) ▸ hc_cast) hc_nat))
      have hδ_coe0 : (δ : ℚ_[p]) ≠ 0 := by simpa using hδ0
      obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hδ_coe0)
      have hx_all_bound : ∀ (x : G), x ∈ S → ∀ m : Fin (1 + s),
          ‖(x.1 m : ℚ_[p])‖ ≤ (p : ℝ) ^ M := fun x hxS m ↦ by
        have hxmem := (mem_fuchsMatrixGroup_iff p π x.1).mp x.2
        have hxrel : ∑ m' : Fin (1 + s), (c m' : ℚ) * x.1 m' = 0 :=
          hcv x.1 (Submodule.subset_span ⟨x, hxS, rfl⟩)
        rw [Fin.sum_univ_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          at hxrel
        have hrel_p : (c (Fin.castAdd s 0) : ℚ_[p]) * (x.1 (Fin.castAdd s 0) : ℚ_[p]) +
            ∑ j : Fin s, (c (Fin.natAdd 1 j) : ℚ_[p]) * (x.1 (Fin.natAdd 1 j) : ℚ_[p]) = 0 := by
          simpa [Rat.cast_intCast] using congrArg (Rat.cast : ℚ → ℚ_[p]) hxrel
        have hsum_eq : (c (Fin.castAdd s 0) : ℚ_[p]) * (x.1 (Fin.castAdd s 0) : ℚ_[p]) =
            -∑ j : Fin s, (c (Fin.natAdd 1 j) : ℚ_[p]) * (x.1 (Fin.natAdd 1 j) : ℚ_[p]) :=
          eq_neg_of_add_eq_zero_left hrel_p
        have hprod : (x.1 (Fin.castAdd s 0) : ℚ_[p]) * (δ : ℚ_[p]) =
            ∑ j : Fin s, (c (Fin.natAdd 1 j) : ℚ_[p]) *
              ((x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p]) -
                (x.1 (Fin.natAdd 1 j) : ℚ_[p])) := by
          simp only [δ, PadicInt.coe_add, PadicInt.coe_intCast, PadicInt.coe_sum,
            PadicInt.coe_mul, mul_add, Finset.mul_sum]
          rw [mul_comm (x.1 (Fin.castAdd s 0) : ℚ_[p]) (c (Fin.castAdd s 0) : ℚ_[p]),
            hsum_eq, neg_add_eq_sub]
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hx0_δ : ‖(x.1 (Fin.castAdd s 0) : ℚ_[p]) * (δ : ℚ_[p])‖ ≤ 1 := by
          rw [hprod]
          refine padic_norm_sum_le Finset.univ _ zero_le_one fun j _ ↦ ?_
          rw [norm_mul, norm_sub_rev]
          have hc_le : ‖(c (Fin.natAdd 1 j) : ℚ_[p])‖ ≤ 1 := by
            simpa only [PadicInt.norm_intCast_eq_padic_norm] using
              (c (Fin.natAdd 1 j) : ℤ_[p]).norm_le_one
          have hj_le : ‖(x.1 (Fin.natAdd 1 j) : ℚ_[p]) -
              (x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p])‖ ≤ 1 := by
            simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using
              hxmem.2 j
          calc ‖(c (Fin.natAdd 1 j) : ℚ_[p])‖ *
                ‖(x.1 (Fin.natAdd 1 j) : ℚ_[p]) -
                  (x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p])‖
              ≤ 1 * 1 := mul_le_mul hc_le hj_le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hx0_le : ‖(x.1 (Fin.castAdd s 0) : ℚ_[p])‖ ≤ (p : ℝ) ^ M := by
          have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast hp.1.pos) M
          have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ M * ‖(δ : ℚ_[p])‖ := by
            have hz : (p : ℝ) ^ M * (p : ℝ) ^ (-M : ℤ) = 1 := by
              rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ hpM_pos.ne']
            rw [← hz]
            exact mul_le_mul_of_nonneg_left hM.le hpM_pos.le
          calc ‖(x.1 (Fin.castAdd s 0) : ℚ_[p])‖
              = ‖(x.1 (Fin.castAdd s 0) : ℚ_[p])‖ * 1 := (mul_one _).symm
            _ ≤ ‖(x.1 (Fin.castAdd s 0) : ℚ_[p])‖ * ((p : ℝ) ^ M * ‖(δ : ℚ_[p])‖) :=
                  mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
            _ = (p : ℝ) ^ M * ‖(x.1 (Fin.castAdd s 0) : ℚ_[p]) * (δ : ℚ_[p])‖ := by
                  rw [norm_mul]; ring
            _ ≤ (p : ℝ) ^ M * 1 := mul_le_mul_of_nonneg_left hx0_δ hpM_pos.le
            _ = (p : ℝ) ^ M := mul_one _
        refine Fin.addCases (fun i ↦ (Subsingleton.elim i 0) ▸ hx0_le) (fun j ↦ ?_) m
        have hj_le : ‖(x.1 (Fin.natAdd 1 j) : ℚ_[p]) -
            (x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p])‖ ≤ 1 := by
          simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using
            hxmem.2 j
        have hprod_le : ‖(x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p])‖ ≤ (p : ℝ) ^ M := by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (π 0 j).norm_le_one |>.trans hx0_le
        have hsplit : (x.1 (Fin.natAdd 1 j) : ℚ_[p]) =
            ((x.1 (Fin.natAdd 1 j) : ℚ_[p]) -
              (x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p])) +
            (x.1 (Fin.castAdd s 0) : ℚ_[p]) * (π 0 j : ℚ_[p]) := by ring
        rw [hsplit]
        exact (Padic.nonarchimedean _ _).trans
          (max_le (hj_le.trans (one_le_pow₀ (by exact_mod_cast hp.1.one_lt.le))) hprod_le)
      have hscaled_int : ∀ x : S, ∀ k : Fin (1 + s),
          ∃ z : ℤ, ((p : ℚ) ^ M) * x.1.1 k = z := fun x k ↦ by
        have hx_inv : ((p : ℚ) ^ M) * x.1.1 k ∈ Rat.addSubgroupInvPrime p := by
          simpa [nsmul_eq_mul] using
            (Rat.addSubgroupInvPrime p).nsmul_mem
              (((mem_fuchsMatrixGroup_iff p π x.1.1).mp x.1.2).1 k) (p ^ M)
        have hnorm' : ‖((((p : ℚ) ^ M) * x.1.1 k : ℚ) : ℚ_[p])‖ ≤ 1 := by
          have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast hp.1.pos) M
          have hnorm_p : ‖((p : ℚ_[p]) ^ M)‖ = ((p : ℝ) ^ M)⁻¹ := by
            rw [norm_pow, Padic.norm_p, inv_pow]
          have heq : ((((p : ℚ) ^ M) * x.1.1 k : ℚ) : ℚ_[p]) =
              (p : ℚ_[p]) ^ M * (x.1.1 k : ℚ_[p]) := by push_cast; rfl
          rw [heq, norm_mul, hnorm_p]
          calc ((p : ℝ) ^ M)⁻¹ * ‖(x.1.1 k : ℚ_[p])‖
              ≤ ((p : ℝ) ^ M)⁻¹ * (p : ℝ) ^ M :=
                  mul_le_mul_of_nonneg_left (hx_all_bound x.1 x.2 k) (by positivity)
            _ = 1 := inv_mul_cancel₀ hpM_pos.ne'
        exact exists_intCast_of_mem_invPrime_of_norm_le_one p hx_inv hnorm'
      obtain ⟨s₀, hs₀S, hs₀0⟩ := exists_mem_ne_zero_of_ne_bot hSb
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (1 + s), s₀.1 k₀ ≠ 0 := by
        by_contra hno; push Not at hno; exact hs₀0 (Subtype.ext (funext hno))
      choose z_fun hz_fun using hscaled_int
      let π_k : S →+ ℤ :=
        { toFun := fun x ↦ z_fun x k₀
          map_zero' := by
            have h0 := hz_fun 0 k₀
            simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero] at h0
            exact_mod_cast h0.symm
          map_add' := fun x y ↦ by
            exact_mod_cast (show ((z_fun (x + y) k₀ : ℤ) : ℚ) =
                ((z_fun x k₀ : ℤ) : ℚ) + ((z_fun y k₀ : ℤ) : ℚ) by
              rw [← hz_fun (x + y) k₀, ← hz_fun x k₀, ← hz_fun y k₀]
              simp only [AddSubgroup.coe_add, Pi.add_apply, mul_add]) }
      have hK_ne : π_k.range ≠ ⊥ := fun hbot ↦ hk₀ <| by
        have hz0 : z_fun ⟨s₀, hs₀S⟩ k₀ = 0 :=
          AddSubgroup.mem_bot.mp (hbot ▸ ⟨⟨s₀, hs₀S⟩, rfl⟩)
        have hq0 := (hz_fun ⟨s₀, hs₀S⟩ k₀).trans (by rw [hz0, Int.cast_zero])
        exact (mul_eq_zero.mp hq0).resolve_left
          (pow_ne_zero M (Nat.cast_ne_zero.mpr hp.1.ne_zero))
      obtain ⟨d, hd_pos, hd_eq⟩ := zmultiples_eq_of_nonzero_subgroup_int hK_ne
      have hd_mem : d ∈ π_k.range := hd_eq ▸ AddSubgroup.mem_zmultiples d
      rcases hd_mem with ⟨w₀, hw₀⟩
      let eK : π_k.range ≃+ ℤ :=
        (AddEquiv.addSubgroupCongr hd_eq).trans (AddSubgroup.zmultiplesEquivInt hd_pos.ne')
      have heK_d : eK ⟨d, hw₀ ▸ ⟨w₀, rfl⟩⟩ = 1 := by
        have h1 : (AddEquiv.addSubgroupCongr hd_eq) ⟨d, hw₀ ▸ ⟨w₀, rfl⟩⟩ =
            ⟨(1 : ℤ) • d, AddSubgroup.zsmul_mem_zmultiples d 1⟩ := Subtype.ext (one_zsmul d).symm
        change AddSubgroup.zmultiplesEquivInt hd_pos.ne'
          ((AddEquiv.addSubgroupCongr hd_eq) ⟨d, hw₀ ▸ ⟨w₀, rfl⟩⟩) = 1
        rw [h1, AddSubgroup.zmultiplesEquivInt_apply_zsmul]
      rw [eq_top_iff]; intro g _
      let ψ : S →+ G :=
        { toFun := fun x ↦ eK (π_k.rangeRestrict x) • g
          map_zero' := by simp
          map_add' := fun x y ↦ by simp [map_add, add_zsmul] }
      have hψw₀ : ψ w₀ = g := by
        have hπ : π_k.rangeRestrict w₀ = ⟨d, hw₀ ▸ ⟨w₀, rfl⟩⟩ := Subtype.ext hw₀
        dsimp [ψ]; rw [hπ, heK_d, one_zsmul]
      exact hψw₀ ▸ (isStronglyInvariant_iff S).mp hSsi ψ w₀

/-- For every prime $p$ and $s \ge 1$ with algebraically independent entries $\pi$,
`FuchsMatrixGroup p 1 s π` is not irreducible (`main.tex:397-401`). -/
theorem not_isIrreducible_fuchsMatrixGroup_one (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    (π : Fin 1 → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[p]))) :
    ¬ IsIrreducible (FuchsMatrixGroup p 1 s π) := by
  intro ⟨_, _, hirr⟩
  let G := FuchsMatrixGroup p 1 s π
  let j₀ : Fin s := ⟨0, hs⟩
  let F : AddSubgroup G :=
    { carrier := {x : G | x.1 (Fin.natAdd 1 j₀) = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by change a.1 _ + b.1 _ = 0; rw [ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by change -a.1 _ = 0; rw [ha, neg_zero] }
  have hFp : IsPureSubgroup F := fun n hn g hng ↦ ⟨g, by
    have hq : (n : ℚ) * g.1 (Fin.natAdd 1 j₀) = 0 := by simpa [F, nsmul_eq_mul] using hng
    exact (mul_eq_zero.mp hq).resolve_left (Nat.cast_ne_zero.mpr hn.ne'), rfl⟩
  have hFfi : IsFullyInvariant F := (isFullyInvariant_iff F).mpr fun φ x hx ↦ by
    obtain ⟨k, hk⟩ := end_eq_zsmul_fuchsMatrixGroup p hs π hπ φ
    rw [hk x]
    change (k : ℚ) * x.1 (Fin.natAdd 1 j₀) = 0
    rw [show x.1 (Fin.natAdd 1 j₀) = 0 from hx, mul_zero]
  rcases hirr F hFp hFfi with hbot | htop
  · have hm : (⟨stdBasis (1 + s) (Fin.castAdd s 0),
        stdBasis_mem_fuchsMatrixGroup p π _⟩ : G) ∈ F := by
      change stdBasis (1 + s) (Fin.castAdd s 0) (Fin.natAdd 1 j₀) = 0
      rw [stdBasis_apply, ite_eq_right_iff]
      intro h; exact absurd h.symm (by simp [Fin.ext_iff])
    rw [hbot, AddSubgroup.mem_bot] at hm
    have := congrFun (congrArg Subtype.val hm) (Fin.castAdd s 0)
    simp at this
  · have hm : (⟨stdBasis (1 + s) (Fin.natAdd 1 j₀),
        stdBasis_mem_fuchsMatrixGroup p π _⟩ : G) ∈ F := by rw [htop]; trivial
    change stdBasis (1 + s) (Fin.natAdd 1 j₀) (Fin.natAdd 1 j₀) = 0 at hm
    simp at hm

/-- Example (`main.tex:397-401`): for every $n \ge 2$, there exists a strongly irreducible
torsion-free group of rational rank $n$ that is not irreducible. -/
theorem exists_isStronglyIrreducible_not_isIrreducible {n : ℕ} (hn : 2 ≤ n) :
    ∃ (G : Type) (_ : AddCommGroup G),
      AddCommGroup.ratRank G = n ∧ IsStronglyIrreducible G ∧ ¬ IsIrreducible G := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨seq, hseq⟩ := exists_seq_padicInt_algebraicIndependent 2
  let s := n - 1
  have hs : 1 ≤ s := by omega
  let π : Fin 1 → Fin s → ℤ_[2] := fun _ j ↦ seq j.1
  let e : (Fin 1 × Fin s) ↪ ℕ :=
    ⟨fun k ↦ k.2.1, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
      Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext h)⟩
  have hπ : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[2])) :=
    hseq.comp e e.injective
  refine ⟨FuchsMatrixGroup 2 1 s π, inferInstance, ?_,
    isStronglyIrreducible_fuchsMatrixGroup_one 2 π hπ,
    not_isIrreducible_fuchsMatrixGroup_one 2 hs π hπ⟩
  rw [ratRank_fuchsMatrixGroup]; omega

end StronglyIrreducibleNotIrreducible

end Papers.arxiv_2307_16224
