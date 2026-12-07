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

import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Non-$p$-Pure Subgroup and Prescribed-Rank Fuchs Constructions (Subsection 2.1)

This module formalizes the remaining Fuchs–Corner matrix constructions from Subsection 2.1 of
Chekhlov and Danchev (`arXiv:2307.16224v1`):

1. **Non-$p$-pure strongly invariant subgroup (Example 2.22, `main.tex:449-483`)**:
   - `fuchsPaperCandidateSubgroup_eq_top`: witness showing that the subgroup
     $\langle a_1, \dots, a_r, p x_1, p x_2, \dots \rangle$ defined in `main.tex:459-461` coincides
     with the entire group $A$ because $p x_{n+1} - x_n \in \langle a_1, \dots, a_r \rangle$.
   - `exists_homogeneous_nonPrimePure_siSubgroup`: repaired construction showing that for every
     rank $r \ge 2$, taking $A = \mathrm{FuchsMatrixGroup}\,2\,1\,(r - 1)\,\pi$ and
     $H = \mathbb{Z} e_0 + 3 A$ yields a homogeneous torsion-free group $A$ of rational rank $r$
     and a strongly invariant subgroup $H$ with $3A < H < A$ that fails $3$-purity while remaining
     $q$-pure for all primes $q \ne 3$.
2. **Prescribed rank sequences of strongly invariant subgroups (Example 2.30, `main.tex:595-609`)**:
   - `exists_isHomogeneous_type_siSubgroup_rank_tri`: part (i), constructing for every
     non-maximal Baer type $\tau$ a homogeneous torsion-free group of type $\tau$ with a strongly
     invariant subgroup of rational rank $(r + 2)(r - 1) / 2$ for every $r \ge 2$.
   - `exists_torsionFree_siSubgroup_rank_two_mul`: part (ii), constructing a torsion-free group
     with a strongly invariant subgroup of rational rank $2r$ for every $r \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.1, Example 2.22 (`main.tex:449-483`): `fuchsPaperCandidateSubgroup`,
    `fuchsPaperCandidateSubgroup_eq_top`, `exists_homogeneous_nonPrimePure_siSubgroup`
  - Subsection 2.1, Example 2.30 (`main.tex:595-609`):
    `exists_isHomogeneous_type_siSubgroup_rank_tri`, `exists_torsionFree_siSubgroup_rank_two_mul`

## Formalization notes

- In Example 2.22 (`main.tex:459-461`), the subgroup
  $H = \langle a_1, \dots, a_r, p x_1, p x_2, \dots \rangle$ of Fuchs's group $A$ coincides with all
  of $A$ (`fuchsPaperCandidateSubgroup_eq_top`). Taking $A = \mathrm{FuchsMatrixGroup}\,2\,1\,
  (r-1)\,\pi$ and $H = \mathbb{Z} e_0 + 3A$ yields a proper strongly invariant subgroup satisfying
  $3A < H < A$ and $\neg \mathrm{IsPrimePure}\,3\,H$ for every $r \ge 2$
  (`exists_homogeneous_nonPrimePure_siSubgroup`).
-/

open scoped DirectSum TensorProduct

public section

namespace Papers.arxiv_2307_16224

section Helpers

private lemma isAddTorsionFree_directSum {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (htf : ∀ i, IsAddTorsionFree (A i)) :
    IsAddTorsionFree (⨁ i, A i) := by
  refine ⟨fun _ hn _ _ _ hab ↦ ?_⟩; ext i
  have hi := congrArg (fun x : ⨁ j, A j ↦ x i) hab
  simp only [DirectSum.smul_apply] at hi
  exact (htf i).eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hi

private lemma nontrivial_directSum {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hnt : ∀ i, Nontrivial (A i)) : Nontrivial (⨁ i, A i) := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have : Nontrivial (A i₀) := hnt i₀
  obtain ⟨a, ha0⟩ := exists_ne (0 : A i₀)
  refine ⟨⟨DirectSum.of A i₀ a, 0, fun h0 ↦ ha0 ?_⟩⟩
  have h1 := congrArg (fun x : ⨁ j, A j ↦ x i₀) h0
  simpa only [DirectSum.of_eq_same, DirectSum.zero_apply] using h1

private lemma ratRank_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    AddCommGroup.ratRank G = AddCommGroup.ratRank H := by
  rw [AddCommGroup.ratRank_def, AddCommGroup.ratRank_def]
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    e.toIntLinearEquiv).finrank_eq

private lemma ratRank_directSum_fin {n : ℕ} {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
    (hfin : ∀ i, 0 < AddCommGroup.ratRank (A i)) :
    AddCommGroup.ratRank (⨁ i : Fin n, A i) = ∑ i : Fin n, AddCommGroup.ratRank (A i) := by
  classical
  let bil : ℚ →ₗ[ℤ] (⨁ i : Fin n, A i) →ₗ[ℤ] (∀ i : Fin n, ℚ ⊗[ℤ] A i) :=
    { toFun := fun q ↦
        { toFun := fun x i ↦ q ⊗ₜ[ℤ] (x i)
          map_add' := fun x y ↦ funext fun i ↦ by
            simp only [DirectSum.add_apply, Pi.add_apply, TensorProduct.tmul_add]
          map_smul' := fun k x ↦ funext fun i ↦ by
            change q ⊗ₜ[ℤ] (k • x i) = k • (q ⊗ₜ[ℤ] x i)
            exact map_smul (TensorProduct.mk ℤ ℚ (A i) q) k (x i) }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun x ↦ funext fun i ↦
        TensorProduct.add_tmul q₁ q₂ (x i)
      map_smul' := fun k q ↦ LinearMap.ext fun x ↦ funext fun i ↦
        (TensorProduct.smul_tmul' k q (x i)).symm }
  let φ0 := TensorProduct.lift bil
  let φ : (ℚ ⊗[ℤ] (⨁ i : Fin n, A i)) →ₗ[ℚ] (∀ i : Fin n, ℚ ⊗[ℤ] A i) :=
    { toFun := φ0
      map_add' := map_add φ0
      map_smul' := fun r z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul q x =>
          ext i
          rw [TensorProduct.smul_tmul']
          change φ0 ((r • q) ⊗ₜ[ℤ] x) i = r • (φ0 (q ⊗ₜ[ℤ] x) i)
          simp only [φ0, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk,
            smul_eq_mul]
          exact (TensorProduct.smul_tmul' r q (x i)).symm
        | add a b ha hb => simp only [smul_add, map_add] at ha hb ⊢; rw [ha, hb] }
  let ψ_i (i : Fin n) : (ℚ ⊗[ℤ] A i) →ₗ[ℚ] (ℚ ⊗[ℤ] (⨁ j : Fin n, A j)) :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (DirectSum.of A i).toIntLinearMap
  let ψ : (∀ i : Fin n, ℚ ⊗[ℤ] A i) →ₗ[ℚ] (ℚ ⊗[ℤ] (⨁ j : Fin n, A j)) :=
    { toFun := fun f ↦ ∑ i : Fin n, ψ_i i (f i)
      map_add' := fun f g ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by simp only [Pi.smul_apply, map_smul, Finset.smul_sum]; rfl }
  have hleft : ∀ z : ℚ ⊗[ℤ] (⨁ i : Fin n, A i), ψ (φ z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      have hψφ : ψ (φ (q ⊗ₜ[ℤ] x)) = ∑ i : Fin n, q ⊗ₜ[ℤ] DirectSum.of A i (x i) := by
        change ∑ i : Fin n, ψ_i i (φ0 (q ⊗ₜ[ℤ] x) i) = ∑ i : Fin n, q ⊗ₜ[ℤ] DirectSum.of A i (x i)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [φ0, TensorProduct.lift.tmul, bil, ψ_i, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq,
          AddMonoidHom.coe_toIntLinearMap]
      have hsum : (∑ i : Fin n, DirectSum.of A i (x i)) = x := by
        ext j
        have hcomp : (∑ i : Fin n, DirectSum.of A i (x i)) j =
            ∑ i : Fin n, (DirectSum.component ℤ (Fin n) A j) (DirectSum.of A i (x i)) :=
          map_sum (DirectSum.component ℤ (Fin n) A j) _ Finset.univ
        rw [hcomp, Finset.sum_eq_single j]
        · exact DirectSum.of_eq_same j (x j)
        · intro i _ hne; exact DirectSum.of_eq_of_ne i j (x i) hne.symm
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hψφ, ← TensorProduct.tmul_sum, hsum]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hright_single : ∀ (i : Fin n) (z : ℚ ⊗[ℤ] A i),
      φ (ψ (Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i z)) =
        Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i z := by
    intro i z
    induction z using TensorProduct.inductionOn with
    | tmul q a =>
      have hψs : ψ (Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i (q ⊗ₜ[ℤ] a)) =
          q ⊗ₜ[ℤ] DirectSum.of A i a := by
        dsimp [ψ]; rw [Finset.sum_eq_single i]
        · simp [ψ_i]
        · intro j _ hne; simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hψs]; ext j
      change q ⊗ₜ[ℤ] ((DirectSum.of A i a) j) =
        (Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i (q ⊗ₜ[ℤ] a)) j
      by_cases hij : j = i
      · subst hij; simp [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne i j a hij, TensorProduct.tmul_zero,
          Pi.single_eq_of_ne hij]
    | add a b ha hb => rw [Pi.single_add, map_add, map_add, ha, hb]
  have hright : ∀ f : ∀ i : Fin n, ℚ ⊗[ℤ] A i, φ (ψ f) = f := fun f ↦ by
    have hf : f = ∑ i : Fin n, Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i (f i) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j] <;>
        simp (config := { contextual := true })
    calc φ (ψ f)
        = φ (ψ (∑ i : Fin n, Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i (f i))) := by
            rw [← hf]
      _ = ∑ i : Fin n, φ (ψ (Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i (f i))) := by
            rw [map_sum, map_sum]
      _ = ∑ i : Fin n, Pi.single (M := fun j : Fin n ↦ ℚ ⊗[ℤ] A j) i (f i) :=
            Finset.sum_congr rfl fun i _ ↦ hright_single i (f i)
      _ = f := hf.symm
  let e : (ℚ ⊗[ℤ] (⨁ i : Fin n, A i)) ≃ₗ[ℚ] (∀ i : Fin n, ℚ ⊗[ℤ] A i) :=
    LinearEquiv.ofLinearMap φ ψ (LinearMap.ext hright) (LinearMap.ext hleft)
  have _ : ∀ i : Fin n, Module.Finite ℚ (ℚ ⊗[ℤ] A i) := fun i ↦
    Module.finite_of_finrank_pos (by simpa [AddCommGroup.ratRank_def] using hfin i)
  rw [AddCommGroup.ratRank_def, e.finrank_eq, Module.finrank_pi_fintype]
  rfl

private lemma padicInt_sub_toZModPow_norm {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (n : ℕ) :
    ‖(a : ℚ_[p]) - (((a.toZModPow n).val : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  have hker : a - ((a.toZModPow n).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have hle := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hker
  rw [← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_natCast] at hle
  rwa [Rat.cast_natCast]

end Helpers

section NonPrimePureAndDiscrepancy

/-- The subgroup $\langle a_1, \dots, a_r, p x_1, p x_2, \dots \rangle \le A$ considered in the
Subsection 2.1 example (`main.tex:459-461`), generated by the standard basis vectors and all
$p$-multiples $p x_{i, n}$ ($n \ge 1$) of `FuchsMatrixGroup p r s π`. -/
noncomputable def fuchsPaperCandidateSubgroup (p : ℕ) [Fact p.Prime] {r s : ℕ}
    (π : Fin r → Fin s → ℤ_[p]) :
    AddSubgroup (FuchsMatrixGroup p r s π) :=
  AddSubgroup.closure
    (Set.range (fun k : Fin (r + s) ↦
        (⟨stdBasis (r + s) k, stdBasis_mem_fuchsMatrixGroup p π k⟩ : FuchsMatrixGroup p r s π)) ∪
      Set.range (fun in_ : Fin r × ℕ ↦
        p • (⟨fuchsApprox p π in_.1 (in_.2 + 1),
          fuchsApprox_mem_fuchsMatrixGroup p π in_.1 (in_.2 + 1)⟩ : FuchsMatrixGroup p r s π)))

/-- Discrepancy witness for Example 2.22 (`main.tex:459-461`): the subgroup
`fuchsPaperCandidateSubgroup p π` ($= \langle a_1, \dots, a_r, p x_1, p x_2, \dots \rangle$)
coincides with all of `FuchsMatrixGroup p r s π`, because $p x_{i, n+1} - x_{i, n} \in
\mathbb{Z}^{r+s}$ for every $n \in \mathbb{N}$. -/
theorem fuchsPaperCandidateSubgroup_eq_top (p : ℕ) [hp : Fact p.Prime] {r s : ℕ}
    (π : Fin r → Fin s → ℤ_[p]) :
    fuchsPaperCandidateSubgroup p π = ⊤ := by
  let G := FuchsMatrixGroup p r s π
  let H := fuchsPaperCandidateSubgroup p π
  have hstd : ∀ k : Fin (r + s), (⟨stdBasis (r + s) k, stdBasis_mem_fuchsMatrixGroup p π k⟩ : G)
      ∈ H := fun k ↦ AddSubgroup.subset_closure (Or.inl ⟨k, rfl⟩)
  have hint : ∀ v : Fin (r + s) → ℤ,
      (⟨fun k ↦ (v k : ℚ), intVec_mem_fuchsMatrixGroup p π v⟩ : G) ∈ H := fun v ↦ by
    have hv : (⟨fun k ↦ (v k : ℚ), intVec_mem_fuchsMatrixGroup p π v⟩ : G) =
        ∑ k : Fin (r + s), v k • ⟨stdBasis (r + s) k, stdBasis_mem_fuchsMatrixGroup p π k⟩ := by
      ext j
      have hcoe : ((∑ k : Fin (r + s), v k •
            (⟨stdBasis (r + s) k, stdBasis_mem_fuchsMatrixGroup p π k⟩ : G) : G) :
            Fin (r + s) → ℚ) = ∑ k : Fin (r + s), (v k : ℚ) • stdBasis (r + s) k := by
        rw [← G.coe_subtype, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Int.cast_smul_eq_zsmul]
      rw [hcoe, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [stdBasis_apply, hne.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hv]; exact sum_mem fun k _ ↦ H.zsmul_mem (hstd k) (v k)
  have happ : ∀ (i : Fin r) (n : ℕ),
      (⟨fuchsApprox p π i n, fuchsApprox_mem_fuchsMatrixGroup p π i n⟩ : G) ∈ H := by
    intro i n
    have hp_next : p • (⟨fuchsApprox p π i (n + 1),
        fuchsApprox_mem_fuchsMatrixGroup p π i (n + 1)⟩ : G) ∈ H :=
      AddSubgroup.subset_closure (Or.inr ⟨(i, n), rfl⟩)
    have hcoeff : ∀ j : Fin s, ∃ d : ℤ,
        (((π i j).toZModPow (n + 1)).val : ℤ) - (((π i j).toZModPow n).val : ℤ) =
          ((p ^ n : ℕ) : ℤ) * d := fun j ↦ by
      let δ : ℤ := (((π i j).toZModPow (n + 1)).val : ℤ) - (((π i j).toZModPow n).val : ℤ)
      have hnorm : ‖(δ : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
        rw [PadicInt.norm_intCast_eq_padic_norm]
        have hsplit : (δ : ℚ_[p]) =
            ((π i j : ℚ_[p]) - ((((π i j).toZModPow n).val : ℚ) : ℚ_[p])) -
            ((π i j : ℚ_[p]) - ((((π i j).toZModPow (n + 1)).val : ℚ) : ℚ_[p])) := by
          simp only [δ, Int.cast_sub, Int.cast_natCast, Rat.cast_natCast]; ring
        rw [hsplit, sub_eq_add_neg]
        refine (Padic.nonarchimedean _ _).trans (max_le (padicInt_sub_toZModPow_norm (π i j) n) ?_)
        rw [norm_neg]
        refine (padicInt_sub_toZModPow_norm (π i j) (n + 1)).trans
          (zpow_le_zpow_right₀ (by exact_mod_cast hp.1.one_lt.le) (by omega))
      obtain ⟨d, hd⟩ := (PadicInt.norm_int_le_pow_iff_dvd).mp hnorm
      exact ⟨d, hd⟩
    choose d hd using hcoeff
    let v : Fin (r + s) → ℤ := Fin.addCases (fun _ ↦ 0) d
    have hv_eq : p • (⟨fuchsApprox p π i (n + 1),
          fuchsApprox_mem_fuchsMatrixGroup p π i (n + 1)⟩ : G) -
          ⟨fuchsApprox p π i n, fuchsApprox_mem_fuchsMatrixGroup p π i n⟩ =
        ⟨fun k ↦ (v k : ℚ), intVec_mem_fuchsMatrixGroup p π v⟩ := by
      ext k
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, Pi.sub_apply]
      rw [Pi.smul_apply, nsmul_eq_mul]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      have hpn0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hp0
      refine Fin.addCases (fun i' ↦ ?_) (fun j ↦ ?_) k
      · simp only [v, Fin.addCases_left, Int.cast_zero, fuchsApprox_castAdd]
        split_ifs with hi'
        · rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hp0, one_mul, sub_self]
        · ring
      · simp only [v, Fin.addCases_right, fuchsApprox_natAdd]
        have hp_mul : (p : ℚ) * ((((π i j).toZModPow (n + 1)).val : ℚ) / (p : ℚ) ^ (n + 1)) =
            (((π i j).toZModPow (n + 1)).val : ℚ) / (p : ℚ) ^ n := by
          rw [pow_succ' (p : ℚ) n]; field_simp [hp0, hpn0]
        rw [hp_mul, ← sub_div, div_eq_iff hpn0]
        exact_mod_cast (hd j).trans (mul_comm _ _)
    have hdiff : p • (⟨fuchsApprox p π i (n + 1),
        fuchsApprox_mem_fuchsMatrixGroup p π i (n + 1)⟩ : G) -
        ⟨fuchsApprox p π i n, fuchsApprox_mem_fuchsMatrixGroup p π i n⟩ ∈ H :=
      hv_eq ▸ hint v
    have hback := H.sub_mem hp_next hdiff
    rwa [sub_sub_cancel] at hback
  have hK : G ≤ H.map G.subtype := by
    change FuchsMatrixGroup p r s π ≤ H.map G.subtype
    rw [fuchsMatrixGroup_def, AddSubgroup.closure_le]
    rintro y (⟨k, rfl⟩ | ⟨⟨i, n⟩, rfl⟩)
    · exact ⟨⟨stdBasis (r + s) k, stdBasis_mem_fuchsMatrixGroup p π k⟩, hstd k, rfl⟩
    · exact ⟨⟨fuchsApprox p π i n, fuchsApprox_mem_fuchsMatrixGroup p π i n⟩, happ i n, rfl⟩
  rw [eq_top_iff]; rintro ⟨x, hxG⟩ _
  rcases AddSubgroup.mem_map.mp (hK hxG) with ⟨y, hyH, hyx⟩
  have hyx' : y = ⟨x, hxG⟩ := Subtype.ext hyx
  exact hyx' ▸ hyH

/-- Repaired Subsection 2.1 example (`main.tex:449-483`): for every rank $r \ge 2$, there exists
a homogeneous torsion-free group $G$ of rational rank $r$ and a strongly invariant subgroup
$H \le G$ satisfying $pG < H < G$ for a prime $p$ (`p = 3`), $\neg \mathrm{IsPrimePure}\,p\,H$,
and `IsPrimePure q H` for all primes $q \ne p$. -/
theorem exists_homogeneous_nonPrimePure_siSubgroup {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : Type) (_ : AddCommGroup G) (H : AddSubgroup G) (p : ℕ),
      p.Prime ∧ IsHomogeneous G ∧ AddCommGroup.ratRank G = r ∧
      IsStronglyInvariant H ∧ nsmulSubgroup G p < H ∧ H < ⊤ ∧
      ¬ IsPrimePure p H ∧ ∀ q : ℕ, q.Prime → q ≠ p → IsPrimePure q H := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨seq, hseq⟩ := exists_seq_padicInt_algebraicIndependent 2
  let s := r - 1
  have hs : 1 ≤ s := by omega
  let π : Fin 1 → Fin s → ℤ_[2] := fun _ j ↦ seq j.1
  let e : (Fin 1 × Fin s) ↪ ℕ :=
    ⟨fun k ↦ k.2.1, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
      Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext h)⟩
  have hπ : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[2])) :=
    hseq.comp e e.injective
  let G := FuchsMatrixGroup 2 1 s π
  let e₀ : G := ⟨stdBasis (1 + s) (Fin.castAdd s 0), stdBasis_mem_fuchsMatrixGroup 2 π _⟩
  let j₀ : Fin s := ⟨0, hs⟩
  let e₁ : G := ⟨stdBasis (1 + s) (Fin.natAdd 1 j₀), stdBasis_mem_fuchsMatrixGroup 2 π _⟩
  let H : AddSubgroup G := AddSubgroup.zmultiples e₀ ⊔ nsmulSubgroup G 3
  have h3_not_inv2 : ∀ x : G, ∀ k : Fin (1 + s), x.1 k ≠ (1 / 3 : ℚ) := fun x k hkx ↦ by
    have hx := ((mem_fuchsMatrixGroup_iff 2 π x.1).mp x.2).1 k
    rw [hkx, Rat.mem_addSubgroupInvPrime_iff_exists_div_pow Nat.prime_two] at hx
    rcases hx with ⟨a, n, han⟩
    have hpow0 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hint : (2 : ℤ) ^ n = 3 * a := by
      have han' : (1 / 3 : ℚ) = (a : ℚ) / (2 : ℚ) ^ n := by simpa using han
      have hq : ((2 : ℤ) ^ n : ℚ) = (3 * a : ℚ) := by
        calc ((2 : ℤ) ^ n : ℚ) = (2 : ℚ) ^ n := by push_cast; rfl
          _ = 3 * ((1 / 3 : ℚ) * (2 : ℚ) ^ n) := by ring
          _ = 3 * (((a : ℚ) / (2 : ℚ) ^ n) * (2 : ℚ) ^ n) := by rw [han']
          _ = (3 * a : ℚ) := by rw [div_mul_cancel₀ _ hpow0]
      exact_mod_cast hq
    have hdvd : 3 ∣ 2 ^ n := ⟨a.natAbs, by
      have := congrArg Int.natAbs hint; simpa [Int.natAbs_mul] using this⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by norm_num)
  have he₀_not_3G : e₀ ∉ nsmulSubgroup G 3 := by
    rintro ⟨y, hy⟩
    have h0 := congrFun (congrArg Subtype.val hy) (Fin.castAdd s 0)
    change (3 : ℚ) * y.1 (Fin.castAdd s 0) = stdBasis (1 + s) (Fin.castAdd s 0) (Fin.castAdd s 0)
      at h0
    simp only [stdBasis_apply, ↓reduceIte] at h0
    exact h3_not_inv2 y (Fin.castAdd s 0) (by linarith)
  have he₁_not_H : e₁ ∉ H := fun he₁H ↦ by
    rcases AddSubgroup.mem_sup.mp he₁H with ⟨_, ⟨k, hk⟩, _, ⟨y, hy⟩, hsum⟩
    have hsum' : k • e₀ + 3 • y = e₁ := by
      rw [← hk, ← hy] at hsum; exact hsum
    have h1 := congrFun (congrArg Subtype.val hsum') (Fin.natAdd 1 j₀)
    have hk1 : ((k • e₀ : G) : Fin (1 + s) → ℚ) (Fin.natAdd 1 j₀) = 0 := by
      rw [AddSubgroup.coe_zsmul, Pi.smul_apply, zsmul_eq_mul]
      change (k : ℚ) * stdBasis (1 + s) (Fin.castAdd s 0) (Fin.natAdd 1 j₀) = 0
      rw [stdBasis_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (by simp [Fin.ext_iff]),
        mul_zero]
    have hy1 : ((3 • y : G) : Fin (1 + s) → ℚ) (Fin.natAdd 1 j₀) =
        3 * y.1 (Fin.natAdd 1 j₀) := by simp [nsmul_eq_mul]
    have he1_val : (e₁ : Fin (1 + s) → ℚ) (Fin.natAdd 1 j₀) = 1 := by
      change stdBasis (1 + s) (Fin.natAdd 1 j₀) (Fin.natAdd 1 j₀) = 1; simp
    have hsum1 : ((k • e₀ + 3 • y : G) : Fin (1 + s) → ℚ) (Fin.natAdd 1 j₀) =
        ((k • e₀ : G) : Fin (1 + s) → ℚ) (Fin.natAdd 1 j₀) +
        ((3 • y : G) : Fin (1 + s) → ℚ) (Fin.natAdd 1 j₀) := rfl
    rw [hsum1, hk1, hy1, zero_add, he1_val] at h1
    exact h3_not_inv2 y (Fin.natAdd 1 j₀) (by linarith)
  have hH_si : IsStronglyInvariant H := by
    rw [isStronglyInvariant_iff]; intro η ⟨h, hhH⟩
    let η' : G →+ G :=
      { toFun := fun x ↦ η ⟨3 • x, AddSubgroup.mem_sup_right ⟨x, rfl⟩⟩
        map_zero' := by
          rw [show (⟨3 • (0 : G), AddSubgroup.mem_sup_right ⟨0, rfl⟩⟩ : H) = 0 by
            ext; simp, map_zero]
        map_add' := fun a b ↦ by
          rw [show (⟨3 • (a + b), AddSubgroup.mem_sup_right ⟨a + b, rfl⟩⟩ : H) =
            ⟨3 • a, AddSubgroup.mem_sup_right ⟨a, rfl⟩⟩ +
            ⟨3 • b, AddSubgroup.mem_sup_right ⟨b, rfl⟩⟩ by ext; simp [smul_add], map_add] }
    obtain ⟨k, hk⟩ := end_eq_zsmul_fuchsMatrixGroup 2 hs π hπ η'
    have hη_mul : ∀ x : H, 3 • η x = k • x.1 := fun x ↦ by
      have hx3 : (⟨3 • x.1, AddSubgroup.mem_sup_right ⟨x.1, rfl⟩⟩ : H) = 3 • x := Subtype.ext rfl
      calc 3 • η x = η (3 • x) := (map_nsmul η 3 x).symm
        _ = η' x.1 := by rw [← hx3]; rfl
        _ = k • x.1 := hk x.1
    have h3_dvd_k : (3 : ℤ) ∣ k := by
      let he₀H : e₀ ∈ H := AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples e₀)
      let y₀ : G := η ⟨e₀, he₀H⟩
      have h0 := congrFun (congrArg Subtype.val (hη_mul ⟨e₀, he₀H⟩)) (Fin.castAdd s 0)
      change (3 : ℚ) * y₀.1 (Fin.castAdd s 0) =
          (k : ℚ) * stdBasis (1 + s) (Fin.castAdd s 0) (Fin.castAdd s 0) at h0
      simp only [stdBasis_apply, ↓reduceIte, mul_one] at h0
      have hy₀_inv := ((mem_fuchsMatrixGroup_iff 2 π y₀.1).mp y₀.2).1 (Fin.castAdd s 0)
      obtain ⟨a, n, han⟩ :=
        (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow Nat.prime_two).mp hy₀_inv
      have hpow0 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hint : (2 : ℤ) ^ n * k = 3 * a := by
        have han' : y₀.1 (Fin.castAdd s 0) = (a : ℚ) / (2 : ℚ) ^ n := by simpa using han
        have hq : ((2 : ℤ) ^ n * k : ℚ) = (3 * a : ℚ) := by
          calc ((2 : ℤ) ^ n * k : ℚ) = (2 : ℚ) ^ n * (k : ℚ) := by push_cast; rfl
            _ = (2 : ℚ) ^ n * (3 * y₀.1 (Fin.castAdd s 0)) := by rw [← h0]
            _ = 3 * (((a : ℚ) / (2 : ℚ) ^ n) * (2 : ℚ) ^ n) := by rw [han']; ring
            _ = (3 * a : ℚ) := by rw [div_mul_cancel₀ _ hpow0]
        exact_mod_cast hq
      have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ n) := by
        exact_mod_cast ((by decide : Nat.Coprime 3 2).pow_right n).isCoprime
      exact hcop.dvd_of_dvd_mul_left ⟨a, hint⟩
    rcases h3_dvd_k with ⟨k', rfl⟩
    have hEq : η ⟨h, hhH⟩ = k' • h :=
      (inferInstance : IsAddTorsionFree G).eq_of_nsmul_eq_nsmul_of_addCommute (by decide : 3 ≠ 0)
        (AddCommute.all _ _) (by rw [hη_mul ⟨h, hhH⟩, mul_zsmul, ← natCast_zsmul]; rfl)
    exact hEq ▸ H.zsmul_mem hhH k'
  refine ⟨G, inferInstance, H, 3, Nat.prime_three, isHomogeneous_fuchsMatrixGroup 2 hs π hπ, ?_,
    hH_si, lt_of_le_of_ne le_sup_right fun h ↦ he₀_not_3G (h ▸ AddSubgroup.mem_sup_left
      (AddSubgroup.mem_zmultiples e₀)), lt_top_iff_ne_top.mpr fun h ↦ he₁_not_H (h ▸ trivial),
    fun hpure ↦ he₁_not_H <| (isPrimePure_iff_of_isAddTorsionFree (by decide) H).mp hpure e₁
      (AddSubgroup.mem_sup_right ⟨e₁, rfl⟩), fun q hq hq3 ↦
    (isPrimePure_iff_of_isAddTorsionFree hq.ne_zero H).mpr fun g hqg ↦ ?_⟩
  · rw [ratRank_fuchsMatrixGroup]; omega
  · have hcop : Nat.Coprime q 3 := (hq.coprime_iff_not_dvd).mpr fun hd ↦
      hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)
    have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q 3 + (3 : ℤ) * Nat.gcdB q 3 := by
      have h0 := Nat.gcd_eq_gcd_ab q 3; rw [hcop.gcd_eq_one] at h0; exact_mod_cast h0
    have hdecomp : g = Nat.gcdA q 3 • (q • g) + 3 • (Nat.gcdB q 3 • g) := by
      calc g = (1 : ℤ) • g := (one_zsmul g).symm
        _ = (Nat.gcdA q 3 * (q : ℤ) + ((3 : ℕ) : ℤ) * Nat.gcdB q 3) • g := by
            rw [mul_comm (Nat.gcdA q 3)]; exact_mod_cast congrArg (· • g) hbez
        _ = Nat.gcdA q 3 • ((q : ℤ) • g) + ((3 : ℕ) : ℤ) • (Nat.gcdB q 3 • g) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = Nat.gcdA q 3 • (q • g) + 3 • (Nat.gcdB q 3 • g) := by
            rw [natCast_zsmul, natCast_zsmul]
    rw [hdecomp]
    exact H.add_mem (H.zsmul_mem hqg _) (AddSubgroup.mem_sup_right ⟨Nat.gcdB q 3 • g, rfl⟩)

end NonPrimePureAndDiscrepancy

section PrescribedRankSequences

private lemma isHomogeneous_of_baerType_directSum {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hnt : ∀ i, Nontrivial (A i)) (htf : ∀ i, IsAddTorsionFree (A i))
    (τ : BaerType) (hτ : ∀ i, ∀ a : A i, a ≠ 0 → baerType (A i) a = τ) :
    IsHomogeneous (⨁ i, A i) ∧ ∀ x : ⨁ i, A i, x ≠ 0 → baerType (⨁ i, A i) x = τ := by
  classical
  have hbaer_x : ∀ x : ⨁ i, A i, x ≠ 0 → baerType (⨁ i, A i) x = τ := by
    intro x hx0
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hx0 (DFinsupp.ext hno)
    have hle : baerType (⨁ i, A i) x ≤ τ := by
      have hmap := baerType_le_map (DirectSum.component ℤ ι A i₀).toAddMonoidHom x
      rwa [show (DirectSum.component ℤ ι A i₀).toAddMonoidHom x = x i₀ from rfl,
        hτ i₀ (x i₀) hi₀] at hmap
    have hge_single : ∀ i : ι, τ ≤ baerType (⨁ j, A j) (DirectSum.of A i (x i)) := fun i ↦ by
      by_cases hxi : x i = 0
      · rw [hxi, map_zero, baerType_zero]; exact le_maxBaerType τ
      · rw [← hτ i (x i) hxi]; exact baerType_le_map (DirectSum.of A i) (x i)
    have hge_sum : ∀ S : Finset ι,
        τ ≤ baerType (⨁ j, A j) (∑ i ∈ S, DirectSum.of A i (x i)) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [baerType_zero, le_maxBaerType]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact inf_le_baerType_add τ (hge_single a) ih
    have hge : τ ≤ baerType (⨁ i, A i) x := by
      have hsum : (∑ i ∈ x.support, DirectSum.of A i (x i)) = x := by
        change x.sum (fun i a ↦ DirectSum.of A i a) = x
        exact DFinsupp.sum_single (f := x)
      exact hsum ▸ hge_sum x.support
    exact le_antisymm hle hge
  refine ⟨⟨nontrivial_directSum hnt, isAddTorsionFree_directSum htf, fun a b ha hb ↦ ?_⟩, hbaer_x⟩
  rw [hbaer_x a ha, hbaer_x b hb]

private lemma sum_add_two_fin_aux (m : ℕ) :
    ∑ i : Fin m, (i.1 + 2) = m * (m + 3) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h2 : 2 ∣ k * (k + 3) := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact dvd_mul_of_dvd_left ⟨t, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨t + 2, by omega⟩ _
    rcases h2 with ⟨t, ht⟩
    have hmul : (k + 1) * (k + 1 + 3) = 2 * (t + k + 2) := by linarith
    rw [ht, hmul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    omega

private lemma sum_add_two_fin (r : ℕ) (hr : 2 ≤ r) :
    ∑ i : Fin (r - 1), (i.1 + 2) = (r + 2) * (r - 1) / 2 := by
  rw [sum_add_two_fin_aux (r - 1)]
  congr 1
  have h1 : r - 1 + 3 = r + 2 := by omega
  rw [h1, mul_comm]

/-- Subsection 2.1, Example (i) (`main.tex:595-597`): for every Baer type $\tau \ne \tau_{\max}$,
there exists a homogeneous torsion-free group $G$ all of whose nonzero elements have type $\tau$
such that, for every natural number $r \ge 2$, $G$ possesses a strongly invariant subgroup of
rational rank $(r + 2)(r - 1) / 2$. -/
theorem exists_isHomogeneous_type_siSubgroup_rank_tri {τ : BaerType} (hτ : τ ≠ maxBaerType) :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsHomogeneous G ∧ (∀ x : G, x ≠ 0 → baerType G x = τ) ∧
      ∀ r : ℕ, 2 ≤ r → ∃ S : AddSubgroup G, IsStronglyInvariant S ∧
        AddCommGroup.ratRank S = (r + 2) * (r - 1) / 2 := by
  classical
  obtain ⟨χ, hχ⟩ := Quotient.exists_rep τ
  obtain ⟨p₀, hp₀_ne_top⟩ : ∃ p₀ : Nat.Primes, χ p₀ ≠ ⊤ := by
    by_contra hall; push Not at hall
    apply hτ; rw [← hχ]; apply Quotient.sound
    refine ⟨?_, fun p ↦ ⟨fun _ ↦ rfl, fun _ ↦ hall p⟩⟩
    have hemp : {p : Nat.Primes | χ p ≠ ⊤} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hp (hall p)
    simp [hemp]
  let χ' : CharacteristicSeq := fun p ↦ if p = p₀ then 0 else χ p
  have hχ'_rel : CharacteristicRel χ' χ := by
    refine ⟨(Set.finite_singleton p₀).subset fun p hp ↦ ?_, fun p ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, χ'] at hp
      by_contra hne; simp only [Set.mem_singleton_iff] at hne; simp [hne] at hp
    · by_cases hp : p = p₀
      · subst hp; simp [χ', hp₀_ne_top]
      · simp [χ', hp]
  have hχ'_eq : Quotient.mk characteristicSetoid χ' = τ :=
    (Quotient.sound hχ'_rel).trans hχ
  let _ : Fact p₀.1.Prime := ⟨p₀.2⟩
  let R : AddSubgroup ℚ := ratTypeSubgroup χ'
  have hR1 : (1 : ℚ) ∈ R := one_mem_ratTypeSubgroup χ'
  have hRp : R ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p₀.1} := fun q hq l hl hdiv heq ↦ by
    subst heq
    have hnd := (mem_ratTypeSubgroup_iff χ' q).mp hq p₀ (by simp [χ'])
    simp only [χ', ↓reduceIte, ENat.toNat_zero, zero_add, pow_one] at hnd
    exact hnd hdiv
  have hbaer_R1 : baerType R ⟨1, hR1⟩ = τ := by
    rw [← hχ'_eq]; exact baerType_ratTypeSubgroup_eq χ' (by simp [Subtype.ext_iff])
  obtain ⟨seq, hseq⟩ := exists_seq_padicInt_algebraicIndependent p₀.1
  let π (m : ℕ) : Fin 1 → Fin (m + 1) → ℤ_[p₀.1] := fun _ j ↦ seq (Nat.pair m j.1)
  let Gm (m : ℕ) : Type := ratScaleSubgroup R (FuchsMatrixGroup p₀.1 1 (m + 1) (π m))
  have hGm_nt : ∀ m : ℕ, Nontrivial (Gm m) := fun m ↦
    (isHomogeneous_ratScale_fuchsMatrixGroup p₀.1 hR1 hRp (Nat.succ_pos m) (π m)
      (by
        let e : (Fin 1 × Fin (m + 1)) ↪ ℕ :=
          ⟨fun k ↦ Nat.pair m k.2.1, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
            Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext (Nat.pair_eq_pair.mp h).2)⟩
        exact hseq.comp e e.injective)).1
  have hGm_baer : ∀ m : ℕ, ∀ a : Gm m, a ≠ 0 → baerType (Gm m) a = τ := fun m a ha ↦ by
    have hπm : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin (m + 1) ↦ (π m k.1 k.2 : ℚ_[p₀.1])) :=
      let e : (Fin 1 × Fin (m + 1)) ↪ ℕ :=
        ⟨fun k ↦ Nat.pair m k.2.1, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
          Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext (Nat.pair_eq_pair.mp h).2)⟩
      hseq.comp e e.injective
    rw [baerType_ratScale_fuchsMatrixGroup_eq p₀.1 hR1 hRp (Nat.succ_pos m) (π m) hπm ha,
      hbaer_R1]
  let G := ⨁ m : ℕ, Gm m
  obtain ⟨hGhom, hGbaer⟩ := isHomogeneous_of_baerType_directSum hGm_nt
    (fun m ↦ inferInstance) τ hGm_baer
  refine ⟨G, inferInstance, hGhom, hGbaer, fun r hr ↦ ?_⟩
  let S : AddSubgroup G := ⨆ i : Fin (r - 1), (DirectSum.of Gm i.1).range
  have hS_si : IsStronglyInvariant S := by
    rw [isStronglyInvariant_iff]; intro ψ ⟨x, hx⟩
    let K : AddSubgroup G :=
      { carrier := {y : G | ∃ hy : y ∈ S, ∀ k : ℕ, r - 1 ≤ k → (ψ ⟨y, hy⟩) k = 0}
        zero_mem' := ⟨S.zero_mem, fun k _ ↦ by
          change (ψ 0) k = 0; rw [map_zero, DirectSum.zero_apply]⟩
        add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ ⟨S.add_mem hu1 hv1, fun k hk ↦ by
          change (ψ (⟨u, hu1⟩ + ⟨v, hv1⟩)) k = 0
          rw [map_add, DirectSum.add_apply, hu2 k hk, hv2 k hk, add_zero]⟩
        neg_mem' := fun {u} ⟨hu1, hu2⟩ ↦ ⟨S.neg_mem hu1, fun k hk ↦ by
          change (ψ (-⟨u, hu1⟩)) k = 0
          rw [map_neg]; change -(ψ ⟨u, hu1⟩) k = 0; rw [hu2 k hk, neg_zero]⟩ }
    have hSK : S ≤ K := iSup_le fun i _ ⟨a, ha⟩ ↦ ha ▸ by
      have hai : ∀ b : Gm i.1, DirectSum.of Gm i.1 b ∈ S := fun b ↦
        AddSubgroup.mem_iSup_of_mem i ⟨b, rfl⟩
      refine ⟨hai a, fun k hk ↦ ?_⟩
      have hik : i.1 ≠ k := by omega
      let φ : Gm i.1 →+ Gm k :=
        { toFun := fun b ↦ (ψ ⟨DirectSum.of Gm i.1 b, hai b⟩) k
          map_zero' := by
            rw [show (⟨DirectSum.of Gm i.1 0, hai 0⟩ : S) = 0 by ext; simp,
              map_zero, DirectSum.zero_apply]
          map_add' := fun b₁ b₂ ↦ by
            have hadd : (⟨DirectSum.of Gm i.1 (b₁ + b₂), hai (b₁ + b₂)⟩ : S) =
                ⟨DirectSum.of Gm i.1 b₁, hai b₁⟩ + ⟨DirectSum.of Gm i.1 b₂, hai b₂⟩ :=
              Subtype.ext (map_add (DirectSum.of Gm i.1) b₁ b₂)
            rw [hadd, map_add, DirectSum.add_apply] }
      let e : ((Fin 1 × Fin (i.1 + 1)) ⊕ (Fin 1 × Fin (k + 1))) ↪ ℕ :=
        ⟨Sum.elim (fun p ↦ Nat.pair i.1 p.2.1) (fun p ↦ Nat.pair k p.2.1), by
          rintro (⟨a₁, b₁⟩ | ⟨a₁, b₁⟩) (⟨a₂, b₂⟩ | ⟨a₂, b₂⟩) h <;> simp only [Sum.elim_inl,
            Sum.elim_inr, Nat.pair_eq_pair] at h
          · exact congrArg Sum.inl (Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext h.2))
          · exact absurd h.1 hik
          · exact absurd h.1.symm hik
          · exact congrArg Sum.inr (Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext h.2))⟩
      have he_eq : ((fun n ↦ (seq n : ℚ_[p₀.1])) ∘ e) = Sum.elim
          (fun p : Fin 1 × Fin (i.1 + 1) ↦ (π i.1 p.1 p.2 : ℚ_[p₀.1]))
          (fun p : Fin 1 × Fin (k + 1) ↦ (π k p.1 p.2 : ℚ_[p₀.1])) := by
        ext (x | x) <;> rfl
      have hπik : AlgebraicIndependent ℚ (Sum.elim
          (fun p : Fin 1 × Fin (i.1 + 1) ↦ (π i.1 p.1 p.2 : ℚ_[p₀.1]))
          (fun p : Fin 1 × Fin (k + 1) ↦ (π k p.1 p.2 : ℚ_[p₀.1]))) :=
        he_eq ▸ hseq.comp e e.injective
      have hφ0 := hom_eq_zero_of_algebraicIndependent_ratScale p₀.1 hR1 hRp le_rfl
        (Nat.succ_pos k) (π i.1) (π k) hπik φ
      exact DFunLike.congr_fun hφ0 a
    have hψ_support : ∀ k : ℕ, (ψ ⟨x, hx⟩) k ≠ 0 → k < r - 1 := fun k hk ↦ by
      by_contra hge; rw [not_lt] at hge; exact hk ((hSK hx).2 k hge)
    rw [← DFinsupp.sum_single (f := ψ ⟨x, hx⟩)]
    refine sum_mem fun k hk ↦ ?_
    have hklt : k < r - 1 := hψ_support k (DFinsupp.mem_support_iff.mp hk)
    exact AddSubgroup.mem_iSup_of_mem ⟨k, hklt⟩ ⟨(ψ ⟨x, hx⟩) k, rfl⟩
  let sumHom : (⨁ i : Fin (r - 1), Gm i.1) →+ G :=
    { toFun := fun f ↦ ∑ i : Fin (r - 1), DirectSum.of Gm i.1 (f i)
      map_zero' := by simp
      map_add' := fun f g ↦ by
        simp only [DirectSum.add_apply, map_add, Finset.sum_add_distrib] }
  have hsum_inj : Function.Injective sumHom := fun f g hfg ↦ by
    refine DFinsupp.ext fun i ↦ ?_
    have hfg' : (sumHom f) i.1 = (sumHom g) i.1 := congrArg (fun z : G ↦ z i.1) hfg
    have hsum_eval : ∀ u : ⨁ j : Fin (r - 1), Gm j.1, (sumHom u) i.1 = u i := fun u ↦ by
      have hcomp : (sumHom u) i.1 =
          ∑ j : Fin (r - 1), (DirectSum.component ℤ ℕ Gm i.1) (DirectSum.of Gm j.1 (u j)) := by
        change (DirectSum.component ℤ ℕ Gm i.1)
          (∑ j : Fin (r - 1), DirectSum.of Gm j.1 (u j)) = _
        exact map_sum (DirectSum.component ℤ ℕ Gm i.1) _ Finset.univ
      rw [hcomp, Finset.sum_eq_single i]
      · exact DirectSum.of_eq_same i.1 (u i)
      · intro j _ hne
        exact DirectSum.of_eq_of_ne j.1 i.1 (u j) (fun h ↦ hne (Fin.ext h).symm)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact (hsum_eval f).symm.trans (hfg'.trans (hsum_eval g))
  have hsum_range : sumHom.range = S := by
    refine le_antisymm ?_ (iSup_le fun i _ ⟨a, ha⟩ ↦ ?_)
    · rintro _ ⟨f, rfl⟩
      change (∑ i : Fin (r - 1), DirectSum.of Gm i.1 (f i)) ∈ S
      exact sum_mem fun i _ ↦ AddSubgroup.mem_iSup_of_mem i ⟨f i, rfl⟩
    · refine ⟨DirectSum.of (fun j : Fin (r - 1) ↦ Gm j.1) i a, ha ▸ ?_⟩
      change ∑ j : Fin (r - 1), DirectSum.of Gm j.1
          ((DirectSum.of (fun j : Fin (r - 1) ↦ Gm j.1) i a) j) = DirectSum.of Gm i.1 a
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        rw [DirectSum.of_eq_of_ne (β := fun k : Fin (r - 1) ↦ Gm k.1) i j a hne, map_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  let eS : (⨁ i : Fin (r - 1), Gm i.1) ≃+ S :=
    (AddEquiv.ofBijective sumHom.rangeRestrict
      ⟨fun _ _ h ↦ hsum_inj (congrArg Subtype.val h),
        sumHom.rangeRestrict_surjective⟩).trans (AddEquiv.addSubgroupCongr hsum_range)
  refine ⟨S, hS_si, ?_⟩
  rw [← ratRank_congr eS, ratRank_directSum_fin fun i ↦ by
    dsimp [Gm]; rw [ratRank_ratScale_fuchsMatrixGroup p₀.1 hR1]; omega]
  have hsum_ranks : (∑ i : Fin (r - 1), AddCommGroup.ratRank (Gm i.1)) =
      ∑ i : Fin (r - 1), (i.1 + 2) := Finset.sum_congr rfl fun i _ ↦ by
    dsimp [Gm]; rw [ratRank_ratScale_fuchsMatrixGroup p₀.1 hR1]; omega
  rw [hsum_ranks, sum_add_two_fin r hr]

/-- Subsection 2.1, Example (ii) (`main.tex:599, 608`): there exists a torsion-free group $G$
such that, for every natural number $r \ge 2$, $G$ possesses a strongly invariant subgroup of
rational rank $2r$. -/
theorem exists_torsionFree_siSubgroup_rank_two_mul :
    ∃ (G : Type) (_ : AddCommGroup G), IsAddTorsionFree G ∧
      ∀ r : ℕ, 2 ≤ r → ∃ S : AddSubgroup G, IsStronglyInvariant S ∧
        AddCommGroup.ratRank S = 2 * r := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨seq, hseq⟩ := exists_seq_padicInt_algebraicIndependent 2
  let π (m : ℕ) : Fin (m + 2) → Fin (m + 2) → ℤ_[2] :=
    fun i j ↦ seq (Nat.pair m (Nat.pair i.1 j.1))
  let Gm (m : ℕ) : Type := FuchsMatrixGroup 2 (m + 2) (m + 2) (π m)
  let G := ⨁ m : ℕ, Gm m
  refine ⟨G, inferInstance, isAddTorsionFree_directSum fun _ ↦ inferInstance, fun r hr ↦ ?_⟩
  let m := r - 2
  let S : AddSubgroup G := (DirectSum.of Gm m).range
  have hS_si : IsStronglyInvariant S := by
    rw [isStronglyInvariant_iff]; intro ψ ⟨x, hx⟩
    rcases hx with ⟨a, rfl⟩
    have hψ_off : ∀ k : ℕ, k ≠ m → (ψ ⟨DirectSum.of Gm m a, ⟨a, rfl⟩⟩) k = 0 := fun k hkm ↦ by
      let φ : Gm m →+ Gm k :=
        { toFun := fun b ↦ (ψ ⟨DirectSum.of Gm m b, ⟨b, rfl⟩⟩) k
          map_zero' := by
            rw [show (⟨DirectSum.of Gm m 0, ⟨0, rfl⟩⟩ : S) = 0 by ext; simp,
              map_zero, DirectSum.zero_apply]
          map_add' := fun b₁ b₂ ↦ by
            have hadd : (⟨DirectSum.of Gm m (b₁ + b₂), ⟨b₁ + b₂, rfl⟩⟩ : S) =
                ⟨DirectSum.of Gm m b₁, ⟨b₁, rfl⟩⟩ + ⟨DirectSum.of Gm m b₂, ⟨b₂, rfl⟩⟩ :=
              Subtype.ext (map_add (DirectSum.of Gm m) b₁ b₂)
            rw [hadd, map_add, DirectSum.add_apply] }
      let e : ((Fin (m + 2) × Fin (m + 2)) ⊕ (Fin (k + 2) × Fin (k + 2))) ↪ ℕ :=
        ⟨Sum.elim (fun p ↦ Nat.pair m (Nat.pair p.1.1 p.2.1))
          (fun p ↦ Nat.pair k (Nat.pair p.1.1 p.2.1)), by
          rintro (⟨a₁, b₁⟩ | ⟨a₁, b₁⟩) (⟨a₂, b₂⟩ | ⟨a₂, b₂⟩) h <;>
            simp only [Sum.elim_inl, Sum.elim_inr, Nat.pair_eq_pair] at h
          · exact congrArg Sum.inl (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
          · exact absurd h.1 (Ne.symm hkm)
          · exact absurd h.1 hkm
          · exact congrArg Sum.inr (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))⟩
      have he_eq : ((fun n ↦ (seq n : ℚ_[2])) ∘ e) = Sum.elim
          (fun p : Fin (m + 2) × Fin (m + 2) ↦ (π m p.1 p.2 : ℚ_[2]))
          (fun p : Fin (k + 2) × Fin (k + 2) ↦ (π k p.1 p.2 : ℚ_[2])) := by
        ext (x | x) <;> rfl
      have hπmk : AlgebraicIndependent ℚ (Sum.elim
          (fun p : Fin (m + 2) × Fin (m + 2) ↦ (π m p.1 p.2 : ℚ_[2]))
          (fun p : Fin (k + 2) × Fin (k + 2) ↦ (π k p.1 p.2 : ℚ_[2]))) :=
        he_eq ▸ hseq.comp e e.injective
      have hφ0 := hom_eq_zero_of_algebraicIndependent 2 (by omega : 1 ≤ m + 2)
        (by omega : 1 ≤ k + 2) (π m) (π k) hπmk φ
      exact DFunLike.congr_fun hφ0 a
    refine ⟨(ψ ⟨DirectSum.of Gm m a, ⟨a, rfl⟩⟩) m, ?_⟩
    ext k
    by_cases hkm : k = m
    · subst hkm; simp [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne m k _ hkm, hψ_off k hkm]
  refine ⟨S, hS_si, ?_⟩
  let eS : Gm m ≃+ S := AddEquiv.ofBijective (DirectSum.of Gm m).rangeRestrict
    ⟨fun _ _ h ↦ DirectSum.of_injective m (congrArg Subtype.val h),
      (DirectSum.of Gm m).rangeRestrict_surjective⟩
  rw [← ratRank_congr eS, show AddCommGroup.ratRank (Gm m) = (m + 2) + (m + 2) from
    ratRank_fuchsMatrixGroup 2 (m + 2) (m + 2) (π m)]
  omega

end PrescribedRankSequences

end Papers.arxiv_2307_16224
