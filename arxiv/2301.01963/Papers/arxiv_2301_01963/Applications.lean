module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradeep K. Rai, "Bogomolov multiplier of
   Lie algebras", arXiv:2301.01963, https://arxiv.org/abs/2301.01963, DOI:
   https://doi.org/10.1016/j.laa.2023.04.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01963.ExactSequence

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generalized Heisenberg Vanishing and Unbounded Dimension (`arXiv:2301.01963`, Sections 1 & 3)

This module formalizes the vanishing and unbounded-dimension theorems from Sections 1 and 3 of
Pradeep K. Rai, *Bogomolov multiplier of Lie Algebras* (`main.tex`):

* **Theorem `\ref{thm}`**
  (`Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_freeClassTwo`,
  `Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_freeClassTwo_fin`): `B₀(L_d) = 0` for
  every freest generalized Heisenberg Lie algebra `L_d = FreeClassTwo Ω (Fin d)` (and any
  `FreeClassTwo Ω α`).
* **Corollary (`main.tex:400-412`)**
  (`Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_heisenbergLie`):
  `B₀(H_{2n+1}) = 0` for every finite-dimensional Heisenberg Lie algebra
  `SymplecticHeisenbergLie Ω n` (`0 < n`).
* **Theorem `\ref{thm1}`**
  (`Papers.arxiv_2301_01963.exists_finiteDimensional_classTwo_finrank_bogomolov_ge`):
  for every `n ≥ 1`, constructs a finite-dimensional class-`2` nilpotent Lie algebra
  `FreeClassTwo Ω (Fin (4 * n + 1)) ⧸ M` with `dim_Ω B(L) ≥ n` (in fact `= n`), reusing the
  disjoint four-tuple ideal infrastructure (`Papers.arxiv_2301_01963.fourTupleGen`,
  `Papers.arxiv_2301_01963.fourTupleIdeal`,
  `Papers.arxiv_2301_01963.bracketSpanSubmodule_fourTupleIdeal_eq_bot`).
* **Intended-domain joint non-vacuity witness**
  (`Papers.arxiv_2301_01963.exists_nontrivial_finiteDimensional_classTwo_bogomolov_witness`):
  exhibits a concrete finite-dimensional non-abelian class-`2` rational Lie algebra with
  nontrivial `B(L)` and `B₀(L)`.

## Main declarations

* `Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_freeClassTwo`,
  `Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_freeClassTwo_fin`,
  `Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_heisenbergLie`.
* `Papers.arxiv_2301_01963.det_eq_zero_of_cross_dets_zero`,
  `Papers.arxiv_2301_01963.fourTupleGen`,
  `Papers.arxiv_2301_01963.linearIndependent_fourTupleGen`,
  `Papers.arxiv_2301_01963.fourTupleIdeal`,
  `Papers.arxiv_2301_01963.fourTupleIdeal_le_center`,
  `Papers.arxiv_2301_01963.fourTupleIdeal_le_derivedSeries_one`,
  `Papers.arxiv_2301_01963.bracketSpanSubmodule_fourTupleIdeal_eq_bot`,
  `Papers.arxiv_2301_01963.exists_finiteDimensional_classTwo_finrank_bogomolov_ge`.
* `Papers.arxiv_2301_01963.exists_nontrivial_finiteDimensional_classTwo_bogomolov_witness`.

## Source correspondence

* `main.tex`:
  Theorem `\ref{thm}` (lines 373–393), Heisenberg `Corollary` (lines 400–412),
  Theorem `\ref{thm1}` (lines 218–220, 416–446).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem `\ref{thm9}` and
Theorem `\ref{thm0}`).
-/

public section

namespace Papers.arxiv_2301_01963

open LieAlgebra LieModule.Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Vanishing of `B₀` for Free Class-2 (`\ref{thm}`) and Heisenberg Lie Algebras -/

section FreeClassTwoAndHeisenberg

/-- For **every** index type `α` and field `Ω`, the cohomological Bogomolov multiplier
`B₀(FreeClassTwo Ω α)` is trivial (`Subsingleton`). -/
theorem subsingleton_bogomolovCohomology_freeClassTwo (Ω α : Type*) [Field Ω] :
    Subsingleton (bogomolovCohomology Ω (FreeClassTwo Ω α)) := by
  rw [subsingleton_bogomolovCohomology_iff, eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl, hvan⟩ := (mem_bogomolovCohomology_iff_exists q).mp hq
  rw [Submodule.mem_bot, secondCohomologyMk_eq_zero_iff]
  let eT := TrivialLieModule.equiv Ω (FreeClassTwo Ω α) Ω
  let altC : (α →₀ Ω) [⋀^Fin 2]→ₗ[Ω] Ω :=
    { toFun := fun v ↦ eT (c.1 ⟨v 0, 0⟩ ⟨v 1, 0⟩)
      map_update_add' := fun v i a b ↦ by
        fin_cases i
        · have ha : (⟨Function.update v 0 (a + b) 0, 0⟩ : FreeClassTwo Ω α) =
              ⟨a, 0⟩ + ⟨b, 0⟩ := FreeClassTwo.ext (by simp) (by simp)
          have h1 : Function.update v 0 (a + b) 1 = v 1 := by simp
          have ha' : (⟨Function.update v 0 a 0, 0⟩ : FreeClassTwo Ω α) = ⟨a, 0⟩ :=
            FreeClassTwo.ext (by simp) rfl
          have hb' : (⟨Function.update v 0 b 0, 0⟩ : FreeClassTwo Ω α) = ⟨b, 0⟩ :=
            FreeClassTwo.ext (by simp) rfl
          dsimp
          rw [ha, h1, ha', hb']
          simp [map_add]
        · have ha : (⟨Function.update v 1 (a + b) 1, 0⟩ : FreeClassTwo Ω α) =
              ⟨a, 0⟩ + ⟨b, 0⟩ := FreeClassTwo.ext (by simp) (by simp)
          have h0 : Function.update v 1 (a + b) 0 = v 0 := by simp
          have ha' : (⟨Function.update v 1 a 1, 0⟩ : FreeClassTwo Ω α) = ⟨a, 0⟩ :=
            FreeClassTwo.ext (by simp) rfl
          have hb' : (⟨Function.update v 1 b 1, 0⟩ : FreeClassTwo Ω α) = ⟨b, 0⟩ :=
            FreeClassTwo.ext (by simp) rfl
          dsimp
          rw [ha, h0, ha', hb']
          simp [map_add]
      map_update_smul' := fun v i r a ↦ by
        fin_cases i
        · have hs : (⟨Function.update v 0 (r • a) 0, 0⟩ : FreeClassTwo Ω α) =
              r • ⟨a, 0⟩ := FreeClassTwo.ext (by simp) (by simp)
          have h1 : Function.update v 0 (r • a) 1 = v 1 := by simp
          have ha' : (⟨Function.update v 0 a 0, 0⟩ : FreeClassTwo Ω α) = ⟨a, 0⟩ :=
            FreeClassTwo.ext (by simp) rfl
          dsimp
          rw [hs, h1, ha']
          simp [map_smul]
        · have hs : (⟨Function.update v 1 (r • a) 1, 0⟩ : FreeClassTwo Ω α) =
              r • ⟨a, 0⟩ := FreeClassTwo.ext (by simp) (by simp)
          have h0 : Function.update v 1 (r • a) 0 = v 0 := by simp
          have ha' : (⟨Function.update v 1 a 1, 0⟩ : FreeClassTwo Ω α) = ⟨a, 0⟩ :=
            FreeClassTwo.ext (by simp) rfl
          dsimp
          rw [hs, h0, ha']
          simp [map_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · dsimp at hv
          have h0 : c.1 ⟨v 1, 0⟩ ⟨v 1, 0⟩ = 0 := c.1.2 ⟨v 1, 0⟩
          rw [hv, h0, map_zero]
        · dsimp at hv
          have h0 : c.1 ⟨v 0, 0⟩ ⟨v 0, 0⟩ = 0 := c.1.2 ⟨v 0, 0⟩
          rw [hv, h0, map_zero]
        · exact absurd rfl hij }
  let μ : ⋀[Ω]^2 (α →₀ Ω) →ₗ[Ω] Ω := exteriorPower.alternatingMapLinearEquiv altC
  let σ : oneCochain Ω (FreeClassTwo Ω α) (TrivialLieModule Ω (FreeClassTwo Ω α) Ω) :=
    { toFun := fun x ↦ -eT.symm (μ x.snd)
      map_add' := fun _ _ ↦ by simp only [FreeClassTwo.snd_add, map_add, neg_add]
      map_smul' := fun _ _ ↦ by
        simp only [FreeClassTwo.snd_smul, map_smul, smul_neg, RingHom.id_apply] }
  refine ⟨σ, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  simp only [twoCochain_val_apply]
  rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial]
  change -σ ⁅x, y⁆ = c.1 x y
  have hlhs : -σ ⁅x, y⁆ = c.1 ⟨x.fst, 0⟩ ⟨y.fst, 0⟩ := by
    apply eT.injective
    simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, neg_neg,
      LinearEquiv.apply_symm_apply, FreeClassTwo.snd_bracket]
    change μ (exteriorPower.ιMulti Ω 2 ![x.fst, y.fst]) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have hx : x = (⟨x.fst, 0⟩ : FreeClassTwo Ω α) + ⟨0, x.snd⟩ :=
    FreeClassTwo.ext (add_zero _).symm (zero_add _).symm
  have hy : y = (⟨y.fst, 0⟩ : FreeClassTwo Ω α) + ⟨0, y.snd⟩ :=
    FreeClassTwo.ext (add_zero _).symm (zero_add _).symm
  have hc01 : c.1 ⟨x.fst, 0⟩ ⟨0, y.snd⟩ = 0 := hvan _ _ <| FreeClassTwo.ext rfl (by
    change exteriorPower.ιMulti Ω 2 ![x.fst, 0] = 0
    exact (exteriorPower.ιMulti Ω 2).map_coord_zero 1 rfl)
  have hc10 : c.1 ⟨0, x.snd⟩ ⟨y.fst, 0⟩ = 0 := hvan _ _ <| FreeClassTwo.ext rfl (by
    change exteriorPower.ιMulti Ω 2 ![0, y.fst] = 0
    exact (exteriorPower.ιMulti Ω 2).map_coord_zero 0 rfl)
  have hc11 : c.1 ⟨0, x.snd⟩ ⟨0, y.snd⟩ = 0 := hvan _ _ <| FreeClassTwo.ext rfl (by
    change exteriorPower.ιMulti Ω 2 ![0, 0] = 0
    exact (exteriorPower.ιMulti Ω 2).map_coord_zero 0 rfl)
  have hadd1 : c.1 (⟨x.fst, 0⟩ + ⟨0, x.snd⟩) = c.1 ⟨x.fst, 0⟩ + c.1 ⟨0, x.snd⟩ :=
    c.1.1.map_add _ _
  have hadd2 : c.1 ⟨x.fst, 0⟩ (⟨y.fst, 0⟩ + ⟨0, y.snd⟩) =
      c.1 ⟨x.fst, 0⟩ ⟨y.fst, 0⟩ + c.1 ⟨x.fst, 0⟩ ⟨0, y.snd⟩ :=
    (c.1.1 ⟨x.fst, 0⟩).map_add _ _
  have hadd3 : c.1 ⟨0, x.snd⟩ (⟨y.fst, 0⟩ + ⟨0, y.snd⟩) =
      c.1 ⟨0, x.snd⟩ ⟨y.fst, 0⟩ + c.1 ⟨0, x.snd⟩ ⟨0, y.snd⟩ :=
    (c.1.1 ⟨0, x.snd⟩).map_add _ _
  conv_rhs => rw [hx, hy, hadd1, LinearMap.add_apply, hadd2, hadd3]
  rw [hc01, hc10, hc11, add_zero, zero_add, add_zero]
  exact hlhs

/-- Finite-rank specialization: for any `d : ℕ`, `FreeClassTwo Ω (Fin d)` satisfies
`B₀(FreeClassTwo Ω (Fin d)) = 0`. -/
theorem subsingleton_bogomolovCohomology_freeClassTwo_fin (Ω : Type*) [Field Ω] (d : ℕ) :
    Subsingleton (bogomolovCohomology Ω (FreeClassTwo Ω (Fin d))) :=
  subsingleton_bogomolovCohomology_freeClassTwo Ω (Fin d)

private def sympAltOfFinsupp (Ω : Type*) [Field Ω] (n : ℕ) :
    (Fin (2 * n) →₀ Ω) [⋀^Fin 2]→ₗ[Ω] Ω where
  toFun v := SymplecticHeisenbergLie.sympForm (fun j ↦ v 0 j) (fun j ↦ v 1 j)
  map_update_add' v i a b := by
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    have h01 : (0 : Fin 2) ≠ 1 := by omega
    fin_cases i
    · change SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 0 (a + b) 0 j)
          (fun j ↦ Function.update v 0 (a + b) 1 j) =
        SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 0 a 0 j)
          (fun j ↦ Function.update v 0 a 1 j) +
        SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 0 b 0 j)
          (fun j ↦ Function.update v 0 b 1 j)
      simp only [Function.update_self, Function.update_of_ne h10, Finsupp.add_apply]
      exact SymplecticHeisenbergLie.sympForm_add_left (fun j ↦ a j) (fun j ↦ b j) (fun j ↦ v 1 j)
    · change SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 1 (a + b) 0 j)
          (fun j ↦ Function.update v 1 (a + b) 1 j) =
        SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 1 a 0 j)
          (fun j ↦ Function.update v 1 a 1 j) +
        SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 1 b 0 j)
          (fun j ↦ Function.update v 1 b 1 j)
      simp only [Function.update_self, Function.update_of_ne h01, Finsupp.add_apply]
      exact SymplecticHeisenbergLie.sympForm_add_right (fun j ↦ v 0 j) (fun j ↦ a j) (fun j ↦ b j)
  map_update_smul' v i r a := by
    have h10 : (1 : Fin 2) ≠ 0 := by omega
    have h01 : (0 : Fin 2) ≠ 1 := by omega
    fin_cases i
    · change SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 0 (r • a) 0 j)
          (fun j ↦ Function.update v 0 (r • a) 1 j) =
        r • SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 0 a 0 j)
          (fun j ↦ Function.update v 0 a 1 j)
      simp only [Function.update_self, Function.update_of_ne h10, Finsupp.smul_apply]
      rw [smul_eq_mul]
      exact SymplecticHeisenbergLie.sympForm_smul_left r (fun j ↦ a j) (fun j ↦ v 1 j)
    · change SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 1 (r • a) 0 j)
          (fun j ↦ Function.update v 1 (r • a) 1 j) =
        r • SymplecticHeisenbergLie.sympForm (fun j ↦ Function.update v 1 a 0 j)
          (fun j ↦ Function.update v 1 a 1 j)
      simp only [Function.update_self, Function.update_of_ne h01, Finsupp.smul_apply]
      rw [smul_eq_mul]
      exact SymplecticHeisenbergLie.sympForm_smul_right r (fun j ↦ v 0 j) (fun j ↦ a j)
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; rw [hv]; exact SymplecticHeisenbergLie.sympForm_self _
    · dsimp at hv; rw [hv]; exact SymplecticHeisenbergLie.sympForm_self _
    · exact absurd rfl hij

private noncomputable def freeClassTwoToHeisenberg (Ω : Type*) [Field Ω] (n : ℕ) :
    FreeClassTwo Ω (Fin (2 * n)) →ₗ⁅Ω⁆ SymplecticHeisenbergLie Ω n where
  toFun x :=
    ⟨fun j ↦ x.fst j, exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) x.snd⟩
  map_add' x y := by
    ext j
    · simp
    · simp [map_add]
  map_smul' r x := by
    ext j
    · simp
    · simp [map_smul]
  map_lie' {x y} := by
    ext j
    · simp
    · change exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)
          (exteriorPower.ιMulti Ω 2 ![x.fst, y.fst]) =
        SymplecticHeisenbergLie.sympForm (fun j ↦ x.fst j) (fun j ↦ y.fst j)
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      rfl

private theorem freeClassTwoToHeisenberg_surjective (Ω : Type*) [Field Ω] {n : ℕ} (hn : 0 < n) :
    Function.Surjective (freeClassTwoToHeisenberg Ω n) := by
  intro ⟨v, z⟩
  let u : Fin (2 * n) →₀ Ω := Finsupp.equivFunOnFinite.symm v
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let g01 : FreeClassTwo Ω (Fin (2 * n)) :=
    ⁅FreeClassTwo.gen Ω (Fin (2 * n)) i0, FreeClassTwo.gen Ω (Fin (2 * n)) i1⁆
  have hg01 : freeClassTwoToHeisenberg Ω n g01 = ⟨0, 1⟩ := by
    ext j
    · simp [g01, freeClassTwoToHeisenberg]
    · simp only [g01, freeClassTwoToHeisenberg, LieHom.coe_mk, FreeClassTwo.snd_bracket,
        FreeClassTwo.fst_gen, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        sympAltOfFinsupp, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, SymplecticHeisenbergLie.sympForm_def]
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp [i0, i1]
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        have h1 : Finsupp.single i0 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ hk0 (by
            have := congrArg Fin.val h; dsimp [i0] at this; omega))
        have h2 : Finsupp.single i0 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ by
            have := congrArg Fin.val h; dsimp [i0] at this; omega)
        rw [h1, h2, zero_mul, zero_mul, sub_zero]
      · intro hk; exact absurd (Finset.mem_univ _) hk
  have hu_map : freeClassTwoToHeisenberg Ω n ⟨u, 0⟩ = ⟨v, 0⟩ := by
    ext j
    · rfl
    · simp [freeClassTwoToHeisenberg]
  refine ⟨⟨u, 0⟩ + z • g01, ?_⟩
  rw [map_add, map_smul, hu_map, hg01]
  ext j <;> simp

/-- For every `n > 0` and field `Ω`, the `(2n + 1)`-dimensional Heisenberg Lie algebra
`SymplecticHeisenbergLie Ω n` has trivial cohomological Bogomolov multiplier
`B₀(SymplecticHeisenbergLie Ω n) = 0`. -/
theorem subsingleton_bogomolovCohomology_heisenbergLie (Ω : Type*) [Field Ω] {n : ℕ}
    (hn : 0 < n) :
    Subsingleton (bogomolovCohomology Ω (SymplecticHeisenbergLie Ω n)) := by
  let q := freeClassTwoToHeisenberg Ω n
  have hq_surj : Function.Surjective q := freeClassTwoToHeisenberg_surjective Ω hn
  let M := q.ker
  let eQuot : (FreeClassTwo Ω (Fin (2 * n)) ⧸ M) ≃ₗ⁅Ω⁆ SymplecticHeisenbergLie Ω n :=
    LieEquiv.ofBijective (M.liftQ q le_rfl)
      ⟨(LieIdeal.liftQ_injective_iff M q le_rfl).mpr le_rfl,
        (LieIdeal.liftQ_surjective_iff M q le_rfl).mpr hq_surj⟩
  let eB : bogomolovCohomology Ω (FreeClassTwo Ω (Fin (2 * n)) ⧸ M) ≃ₗ[Ω]
      bogomolovCohomology Ω (SymplecticHeisenbergLie Ω n) := bogomolovCohomologyCongr eQuot
  let eR := bogomolovQuotEquivRightOfSubsingleton
    (subsingleton_bogomolovCohomology_freeClassTwo Ω (Fin (2 * n))) M
  suffices Subsingleton (BogomolovExactRightQuot M) from
    (eB.symm.trans eR).toEquiv.subsingleton
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨x, hxM, _⟩ _
  rw [Submodule.mem_comap, Submodule.coe_subtype]
  change x ∈ bracketSpanSubmodule Ω (FreeClassTwo Ω (Fin (2 * n))) M.toSubmodule
  have hxfst : x.fst = 0 := by
    ext j
    exact congrArg (fun p : SymplecticHeisenbergLie Ω n ↦ p.vec j) (LieHom.mem_ker.mp hxM)
  have hxalt : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) x.snd = 0 :=
    congrArg SymplecticHeisenbergLie.centerCoord (LieHom.mem_ker.mp hxM)
  let b := (Finsupp.basisSingleOne : Module.Basis (Fin (2 * n)) Ω (Fin (2 * n) →₀ Ω))
  let b2 := b.exteriorPower 2
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let i1 : Fin (2 * n) := ⟨1, by omega⟩
  let e01 : FreeClassTwo Ω (Fin (2 * n)) :=
    ⁅FreeClassTwo.gen Ω (Fin (2 * n)) i0, FreeClassTwo.gen Ω (Fin (2 * n)) i1⁆
  have he01_alt : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) e01.snd = 1 := by
    have hq01 : (q e01).centerCoord = 1 := by
      simp only [q, e01, freeClassTwoToHeisenberg, LieHom.coe_mk, FreeClassTwo.snd_bracket,
        FreeClassTwo.fst_gen, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        sympAltOfFinsupp, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, SymplecticHeisenbergLie.sympForm_def]
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp [i0, i1]
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        have h1 : Finsupp.single i0 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ hk0 (by
            have := congrArg Fin.val h; dsimp [i0] at this; omega))
        have h2 : Finsupp.single i0 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ by
            have := congrArg Fin.val h; dsimp [i0] at this; omega)
        rw [h1, h2, zero_mul, zero_mul, sub_zero]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    exact hq01
  have hbasis_mem : ∀ s : Set.powersetCard (Fin (2 * n)) 2,
      (⟨0, b2 s⟩ : FreeClassTwo Ω (Fin (2 * n))) -
          (exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s)) • e01 ∈
        bracketSpanSubmodule Ω (FreeClassTwo Ω (Fin (2 * n))) M.toSubmodule := by
    intro s
    let p0 : Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm s 0
    let p1 : Fin (2 * n) := Set.powersetCard.ofFinEmbEquiv.symm s 1
    have hp_lt : p0 < p1 :=
      (s.val.orderEmbOfFin s.prop).strictMono (by decide : (0 : Fin 2) < 1)
    have hb2s : b2 s =
        exteriorPower.ιMulti Ω 2 ![Finsupp.single p0 (1 : Ω), Finsupp.single p1 1] := by
      dsimp only [b2]
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      congr 1
      ext k; fin_cases k <;> rfl
    have hgen_eq : (⟨0, b2 s⟩ : FreeClassTwo Ω (Fin (2 * n))) =
        ⁅FreeClassTwo.gen Ω (Fin (2 * n)) p0, FreeClassTwo.gen Ω (Fin (2 * n)) p1⁆ :=
      FreeClassTwo.ext (by simp)
        (by rw [FreeClassTwo.snd_bracket, FreeClassTwo.fst_gen, FreeClassTwo.fst_gen]; exact hb2s)
    have halt_val : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s) =
        SymplecticHeisenbergLie.sympForm (fun j ↦ Finsupp.single p0 (1 : Ω) j)
          (fun j ↦ Finsupp.single p1 (1 : Ω) j) := by
      rw [hb2s, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      rfl
    have hcases :
        (p1.1 = p0.1 + 1 ∧ p0.1 % 2 = 0) ∨ ¬ (p1.1 = p0.1 + 1 ∧ p0.1 % 2 = 0) := em _
    rcases hcases with ⟨hp1_eq, hp0_ev⟩ | hnot
    · let r : Fin n := ⟨p0.1 / 2, by omega⟩
      have hp0_val : p0 = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have hp1_val : p1 = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have hp01_val : p0.1 = 2 * r.1 := congrArg Fin.val hp0_val
      have hp11_val : p1.1 = 2 * r.1 + 1 := congrArg Fin.val hp1_val
      have halt1 : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s) = 1 := by
        rw [halt_val, SymplecticHeisenbergLie.sympForm_def, Finset.sum_eq_single r]
        · simp [hp0_val, hp1_val]
        · intro k _ hk
          have hkr : k.1 ≠ r.1 := fun h ↦ hk (Fin.ext h)
          have h1 : Finsupp.single p0 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
            Finsupp.single_eq_of_ne (fun h ↦ hkr (by
              have := congrArg Fin.val h; dsimp at this; omega))
          have h2 : Finsupp.single p0 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
            Finsupp.single_eq_of_ne (fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega)
          rw [h1, h2, zero_mul, zero_mul, sub_zero]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      rw [halt1, one_smul]
      by_cases hr0 : r.1 = 0
      · have hp0_0 : p0 = i0 := Fin.ext (by dsimp [i0]; omega)
        have hp1_1 : p1 = i1 := Fin.ext (by dsimp [i1]; omega)
        rw [hgen_eq, hp0_0, hp1_1,
          show (e01 - e01 : FreeClassTwo Ω (Fin (2 * n))) = 0 from sub_self e01]
        exact Submodule.zero_mem _
      · let x_r : FreeClassTwo Ω (Fin (2 * n)) := FreeClassTwo.gen Ω (Fin (2 * n)) p0
        let y_r : FreeClassTwo Ω (Fin (2 * n)) := FreeClassTwo.gen Ω (Fin (2 * n)) p1
        let x_0 : FreeClassTwo Ω (Fin (2 * n)) := FreeClassTwo.gen Ω (Fin (2 * n)) i0
        let y_0 : FreeClassTwo Ω (Fin (2 * n)) := FreeClassTwo.gen Ω (Fin (2 * n)) i1
        have h3 : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)
            ⁅x_r, y_0⁆.snd = 0 := by
          simp only [x_r, y_0, FreeClassTwo.snd_bracket, FreeClassTwo.fst_gen,
            exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, sympAltOfFinsupp,
            AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, SymplecticHeisenbergLie.sympForm_def]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk0 : k.1 = 0
          · have ha : Finsupp.single p0 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ hr0 (by
                have := congrArg Fin.val h; dsimp at this; omega))
            have hb : Finsupp.single p0 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega)
            rw [ha, hb, zero_mul, zero_mul, sub_zero]
          · have hc : Finsupp.single i1 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ hk0 (by
                have := congrArg Fin.val h; dsimp [i1] at this; omega))
            have hd : Finsupp.single i1 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp [i1] at this; omega)
            rw [hc, hd, mul_zero, mul_zero, sub_zero]
        have h4 : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)
            ⁅x_0, y_r⁆.snd = 0 := by
          simp only [x_0, y_r, FreeClassTwo.snd_bracket, FreeClassTwo.fst_gen,
            exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, sympAltOfFinsupp,
            AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, SymplecticHeisenbergLie.sympForm_def]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk0 : k.1 = 0
          · have hc : Finsupp.single p1 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ hr0 (by
                have := congrArg Fin.val h; dsimp at this; omega))
            have hd : Finsupp.single p1 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega)
            rw [hc, hd, mul_zero, mul_zero, sub_zero]
          · have ha : Finsupp.single i0 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ hk0 (by
                have := congrArg Fin.val h; dsimp [i0] at this; omega))
            have hb : Finsupp.single i0 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
              Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp [i0] at this; omega)
            rw [ha, hb, zero_mul, zero_mul, sub_zero]
        have hker_main : ⁅x_r - x_0, y_r + y_0⁆ ∈ M := by
          rw [LieHom.mem_ker]
          ext j
          · simp [q, freeClassTwoToHeisenberg]
          · simp only [q, freeClassTwoToHeisenberg, LieHom.coe_mk, lie_add, sub_lie, map_add,
              map_sub]
            have h1 : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)
                ⁅x_r, y_r⁆.snd = 1 := by
              rw [← hgen_eq]; exact halt1
            have h2 : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)
                ⁅x_0, y_0⁆.snd = 1 := he01_alt
            simp only [SymplecticHeisenbergLie.centerCoord_add,
              SymplecticHeisenbergLie.centerCoord_sub, SymplecticHeisenbergLie.centerCoord_zero]
            rw [h1, h2, h3, h4]
            ring
        have hker_r0 : ⁅x_r, y_0⁆ ∈ M := by
          rw [LieHom.mem_ker]
          ext j
          · simp [q, freeClassTwoToHeisenberg]
          · exact h3
        have hker_0r : ⁅x_0, y_r⁆ ∈ M := by
          rw [LieHom.mem_ker]
          ext j
          · simp [q, freeClassTwoToHeisenberg]
          · exact h4
        have heq_comb : (⟨0, b2 s⟩ : FreeClassTwo Ω (Fin (2 * n))) - e01 =
            ⁅x_r - x_0, y_r + y_0⁆ - ⁅x_r, y_0⁆ + ⁅x_0, y_r⁆ := by
          rw [hgen_eq]
          change ⁅x_r, y_r⁆ - ⁅x_0, y_0⁆ = ⁅x_r - x_0, y_r + y_0⁆ - ⁅x_r, y_0⁆ + ⁅x_0, y_r⁆
          rw [sub_lie, lie_add, lie_add]
          abel
        rw [heq_comb]
        exact Submodule.add_mem _ (Submodule.sub_mem _
          (bracket_mem_bracketSpanSubmodule hker_main)
          (bracket_mem_bracketSpanSubmodule hker_r0))
          (bracket_mem_bracketSpanSubmodule hker_0r)
    · have halt0 : exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s) = 0 := by
        rw [halt_val, SymplecticHeisenbergLie.sympForm_def]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have h12 : ¬ (p0.1 = 2 * k.1 ∧ p1.1 = 2 * k.1 + 1) := fun ⟨h0, h1⟩ ↦
          hnot ⟨by omega, by omega⟩
        have hprod1 : Finsupp.single p0 (1 : Ω) ⟨2 * k.1, by omega⟩ *
            Finsupp.single p1 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ = 0 := by
          by_cases h0 : p0.1 = 2 * k.1
          · have h1 : p1.1 ≠ 2 * k.1 + 1 := fun h ↦ h12 ⟨h0, h⟩
            have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ p1 := fun h ↦
              h1 (congrArg Fin.val h).symm
            rw [Finsupp.single_eq_of_ne hne, mul_zero]
          · have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ p0 := fun h ↦
              h0 (congrArg Fin.val h).symm
            rw [Finsupp.single_eq_of_ne hne, zero_mul]
        have hprod2 : Finsupp.single p0 (1 : Ω) ⟨2 * k.1 + 1, by omega⟩ *
            Finsupp.single p1 (1 : Ω) ⟨2 * k.1, by omega⟩ = 0 := by
          by_cases h0 : p0.1 = 2 * k.1 + 1
          · have hlt : p1.1 ≠ 2 * k.1 := by have := hp_lt; omega
            have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ p1 := fun h ↦
              hlt (congrArg Fin.val h).symm
            rw [Finsupp.single_eq_of_ne hne, mul_zero]
          · have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ p0 := fun h ↦
              h0 (congrArg Fin.val h).symm
            rw [Finsupp.single_eq_of_ne hne, zero_mul]
        rw [hprod1, hprod2, sub_zero]
      rw [halt0, zero_smul, sub_zero, hgen_eq]
      refine bracket_mem_bracketSpanSubmodule ?_
      change ⁅FreeClassTwo.gen Ω (Fin (2 * n)) p0, FreeClassTwo.gen Ω (Fin (2 * n)) p1⁆ ∈ q.ker
      rw [LieHom.mem_ker]
      ext j
      · simp [q, freeClassTwoToHeisenberg]
      · change exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)
            ⁅FreeClassTwo.gen Ω (Fin (2 * n)) p0, FreeClassTwo.gen Ω (Fin (2 * n)) p1⁆.snd = 0
        rw [← hgen_eq]
        exact halt0
  have hx_decomp : x = ∑ s : Set.powersetCard (Fin (2 * n)) 2,
      (b2.repr x.snd s) •
        ((⟨0, b2 s⟩ : FreeClassTwo Ω (Fin (2 * n))) -
          (exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s)) • e01) := by
    have hsum_snd : ∑ s, b2.repr x.snd s • b2 s = x.snd := b2.sum_repr x.snd
    have hcoeff0 : ∑ s, b2.repr x.snd s *
        exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s) = 0 := by
      have hx_lin : (∑ s, b2.repr x.snd s • b2 s) = x.snd := hsum_snd
      have := congrArg (exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n)) hx_lin
      rw [map_sum] at this
      simp only [map_smul, smul_eq_mul] at this
      exact this.trans hxalt
    apply FreeClassTwo.ext
    · rw [hxfst]; simp [e01]
    · simp only [FreeClassTwo.snd_sum, FreeClassTwo.snd_smul, FreeClassTwo.snd_sub, smul_sub]
      rw [Finset.sum_sub_distrib, hsum_snd]
      have he01_zero : (∑ s, b2.repr x.snd s •
          ((exteriorPower.alternatingMapLinearEquiv (sympAltOfFinsupp Ω n) (b2 s)) • e01.snd)) =
          0 := by
        simp only [smul_smul, ← Finset.sum_smul, hcoeff0, zero_smul]
      rw [he01_zero, sub_zero]
  rw [hx_decomp]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hbasis_mem s)

end FreeClassTwoAndHeisenberg

/-! ### Unbounded Dimension of `B(L)` (`\ref{thm1}`) and Disjoint Four-Tuple Helper -/

section UnboundedDimensionThm1

/-- Algebraic Plücker vanishing helper: if `a₁ b₃ = a₃ b₁`, `a₁ b₄ = a₄ b₁`, and
`a₁ b₂ - a₂ b₁ = a₃ b₄ - a₄ b₃` over a field `Ω`, then `a₁ b₂ - a₂ b₁ = 0`. -/
theorem det_eq_zero_of_cross_dets_zero {Ω : Type*} [Field Ω]
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Ω}
    (h13 : a₁ * b₃ - a₃ * b₁ = 0) (h14 : a₁ * b₄ - a₄ * b₁ = 0)
    (heq : a₁ * b₂ - a₂ * b₁ = a₃ * b₄ - a₄ * b₃) :
    a₁ * b₂ - a₂ * b₁ = 0 := by
  by_cases ha₁ : a₁ = 0
  · by_cases hb₁ : b₁ = 0
    · simp [ha₁, hb₁]
    · have ha₃ : a₃ = 0 := by
        rw [ha₁, zero_mul, zero_sub, neg_eq_zero] at h13
        exact (mul_eq_zero.mp h13).resolve_right hb₁
      have ha₄ : a₄ = 0 := by
        rw [ha₁, zero_mul, zero_sub, neg_eq_zero] at h14
        exact (mul_eq_zero.mp h14).resolve_right hb₁
      rw [heq, ha₃, ha₄, zero_mul, zero_mul, sub_zero]
  · have hb₃ : a₁ * b₃ = a₃ * b₁ := sub_eq_zero.mp h13
    have hb₄ : a₁ * b₄ = a₄ * b₁ := sub_eq_zero.mp h14
    have hmul : a₁ * (a₃ * b₄ - a₄ * b₃) = 0 := by
      calc a₁ * (a₃ * b₄ - a₄ * b₃)
          = a₃ * (a₁ * b₄) - a₄ * (a₁ * b₃) := by ring
        _ = a₃ * (a₄ * b₁) - a₄ * (a₃ * b₁) := by rw [hb₄, hb₃]
        _ = 0 := by ring
    exact heq.trans ((mul_eq_zero.mp hmul).resolve_left ha₁)

/-- Canonical `4`-tuple generator `⁅e_{idx(k,0)}, e_{idx(k,1)}⁆ + ⁅e_{idx(k,2)}, e_{idx(k,3)}⁆`
in `FreeClassTwo Ω α`. -/
noncomputable def fourTupleGen (Ω : Type*) {α ι : Type*} [Field Ω]
    (idx : ι × Fin 4 → α) (k : ι) : FreeClassTwo Ω α :=
  ⁅FreeClassTwo.gen Ω α (idx (k, 0)), FreeClassTwo.gen Ω α (idx (k, 1))⁆ +
    ⁅FreeClassTwo.gen Ω α (idx (k, 2)), FreeClassTwo.gen Ω α (idx (k, 3))⁆

private lemma ιMultiDual_bracket_pair {Ω α : Type*} [Field Ω] [LinearOrder α]
    (a b : FreeClassTwo Ω α) {i j : α} (hij : i < j) :
    exteriorPower.ιMultiDual Ω 2 (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω))
        ⟨{i, j}, Finset.card_pair hij.ne⟩ ⁅a, b⁆.snd =
      a.fst i * b.fst j - a.fst j * b.fst i := by
  let s : Set.powersetCard α 2 := ⟨{i, j}, Finset.card_pair hij.ne⟩
  have hcard : ({i, j} : Finset α).card = 2 := Finset.card_pair hij.ne
  have hm0 := DFunLike.congr_fun (Set.powersetCard.ofFinEmbEquiv_symm_apply s) 0
  have hm1 := DFunLike.congr_fun (Set.powersetCard.ofFinEmbEquiv_symm_apply s) 1
  have hlt : Set.powersetCard.ofFinEmbEquiv.symm s 0 <
      Set.powersetCard.ofFinEmbEquiv.symm s 1 := by
    rw [hm0, hm1]
    exact (({i, j} : Finset α).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
  have hmem0 : (Set.powersetCard.ofFinEmbEquiv.symm s 0 : α) ∈ ({i, j} : Finset α) := by
    rw [hm0]; exact Finset.orderEmbOfFin_mem _ hcard 0
  have hmem1 : (Set.powersetCard.ofFinEmbEquiv.symm s 1 : α) ∈ ({i, j} : Finset α) := by
    rw [hm1]; exact Finset.orderEmbOfFin_mem _ hcard 1
  have hs0 : (Set.powersetCard.ofFinEmbEquiv.symm s 0 : α) = i := by
    rcases Finset.mem_insert.mp hmem0 with h0 | h0 <;>
      rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hlt.ne
    · exact h0
    · rw [Finset.mem_singleton] at h0
      exact absurd (h0 ▸ h1 ▸ hlt) (not_lt_of_gt hij)
    · rw [Finset.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) hlt.ne
  have hs1 : (Set.powersetCard.ofFinEmbEquiv.symm s 1 : α) = j := by
    rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · rw [h1, hs0] at hlt
      exact absurd hlt (lt_irrefl i)
    · exact Finset.mem_singleton.mp h1
  rw [FreeClassTwo.snd_bracket, exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Module.Basis.coord_apply,
    Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
  change a.fst (Set.powersetCard.ofFinEmbEquiv.symm s 0) *
      b.fst (Set.powersetCard.ofFinEmbEquiv.symm s 1) -
    a.fst (Set.powersetCard.ofFinEmbEquiv.symm s 1) *
      b.fst (Set.powersetCard.ofFinEmbEquiv.symm s 0) = _
  rw [hs0, hs1]

private lemma ιMultiDual_fourTupleGen_left {Ω α ι : Type*} [Field Ω] [LinearOrder α]
    [DecidableEq ι] (idx : ι × Fin 4 → α) (hidx : Function.Injective idx)
    (hord : ∀ k : ι, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3))
    (k m : ι) :
    exteriorPower.ιMultiDual Ω 2 (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω))
        ⟨{idx (m, 0), idx (m, 1)}, Finset.card_pair (hord m).1.ne⟩
        (fourTupleGen Ω idx k).snd =
      if k = m then 1 else 0 := by
  rw [fourTupleGen, FreeClassTwo.snd_add, map_add,
    ιMultiDual_bracket_pair _ _ (hord m).1, ιMultiDual_bracket_pair _ _ (hord m).1]
  simp only [FreeClassTwo.fst_gen, Finsupp.single_apply]
  by_cases hkm : k = m
  · subst hkm
    have h01 : idx (k, 0) ≠ idx (k, 1) := (hord k).1.ne
    have h31 : idx (k, 3) ≠ idx (k, 1) := fun h ↦ by cases hidx h
    have h30 : idx (k, 3) ≠ idx (k, 0) := fun h ↦ by cases hidx h
    simp [h01, h01.symm, h31, h30]
  · have h00 : idx (k, 0) ≠ idx (m, 0) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    have h01 : idx (k, 0) ≠ idx (m, 1) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    have h20 : idx (k, 2) ≠ idx (m, 0) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    have h21 : idx (k, 2) ≠ idx (m, 1) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    simp [hkm, h00, h01, h20, h21]

private lemma ιMultiDual_fourTupleGen_right {Ω α ι : Type*} [Field Ω] [LinearOrder α]
    [DecidableEq ι] (idx : ι × Fin 4 → α) (hidx : Function.Injective idx)
    (hord : ∀ k : ι, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3))
    (k m : ι) :
    exteriorPower.ιMultiDual Ω 2 (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω))
        ⟨{idx (m, 2), idx (m, 3)}, Finset.card_pair (hord m).2.ne⟩
        (fourTupleGen Ω idx k).snd =
      if k = m then 1 else 0 := by
  rw [fourTupleGen, FreeClassTwo.snd_add, map_add,
    ιMultiDual_bracket_pair _ _ (hord m).2, ιMultiDual_bracket_pair _ _ (hord m).2]
  simp only [FreeClassTwo.fst_gen, Finsupp.single_apply]
  by_cases hkm : k = m
  · subst hkm
    have h23 : idx (k, 2) ≠ idx (k, 3) := (hord k).2.ne
    have h02 : idx (k, 0) ≠ idx (k, 2) := fun h ↦ by cases hidx h
    have h03 : idx (k, 0) ≠ idx (k, 3) := fun h ↦ by cases hidx h
    simp [h23, h23.symm, h02, h03]
  · have h02 : idx (k, 0) ≠ idx (m, 2) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    have h03 : idx (k, 0) ≠ idx (m, 3) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    have h22 : idx (k, 2) ≠ idx (m, 2) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    have h23 : idx (k, 2) ≠ idx (m, 3) := fun h ↦ hkm (congrArg Prod.fst (hidx h))
    simp [hkm, h02, h03, h22, h23]

/-- Linear independence of `fourTupleGen Ω idx` for any injective four-tuple indexing `idx`. -/
theorem linearIndependent_fourTupleGen {Ω α ι : Type*} [Field Ω] [LinearOrder α]
    (idx : ι × Fin 4 → α) (hidx : Function.Injective idx)
    (hord : ∀ k : ι, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3)) :
    LinearIndependent Ω (fourTupleGen Ω idx) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc k hk
  have hsnd := congrArg (fun z : FreeClassTwo Ω α ↦
    exteriorPower.ιMultiDual Ω 2 (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω))
      ⟨{idx (k, 0), idx (k, 1)}, Finset.card_pair (hord k).1.ne⟩ z.snd) hc
  rw [FreeClassTwo.snd_zero, map_zero, FreeClassTwo.snd_sum, map_sum] at hsnd
  simp only [FreeClassTwo.snd_smul, map_smul, smul_eq_mul,
    ιMultiDual_fourTupleGen_left idx hidx hord] at hsnd
  simpa [Finset.sum_ite_eq', hk] using hsnd

/-- Ideal generated by `fourTupleGen Ω idx` inside `FreeClassTwo Ω α`. -/
noncomputable def fourTupleIdeal (Ω : Type*) {α ι : Type*} [Field Ω]
    (idx : ι × Fin 4 → α) : LieIdeal Ω (FreeClassTwo Ω α) :=
  { Submodule.span Ω (Set.range (fourTupleGen Ω idx)) with
    lie_mem := by
      intro x y hy
      have hyD : y.fst = 0 := by
        induction hy using Submodule.span_induction with
        | mem _ h => obtain ⟨k, rfl⟩ := h; simp [fourTupleGen]
        | zero => rfl
        | add _ _ _ _ ha hb => simp [ha, hb]
        | smul _ _ _ ha => simp [ha]
      have hbr : ⁅x, y⁆ = 0 := FreeClassTwo.ext rfl (by
        rw [FreeClassTwo.snd_bracket, hyD]
        exact (exteriorPower.ιMulti Ω 2).map_coord_zero 1 rfl)
      rw [hbr]
      exact Submodule.zero_mem _ }

/-- When `α` is nontrivial, `fourTupleIdeal Ω idx` is contained in `center Ω (FreeClassTwo Ω α)`. -/
theorem fourTupleIdeal_le_center {Ω α ι : Type*} [Field Ω] [Nontrivial α]
    (idx : ι × Fin 4 → α) :
    fourTupleIdeal Ω idx ≤ center Ω (FreeClassTwo Ω α) := by
  intro y hy
  rw [FreeClassTwo.mem_center_iff_of_nontrivial]
  change y ∈ Submodule.span Ω (Set.range (fourTupleGen Ω idx)) at hy
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨k, rfl⟩ := h; simp [fourTupleGen]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- `fourTupleIdeal Ω idx` is contained in `derivedSeries Ω (FreeClassTwo Ω α) 1`. -/
theorem fourTupleIdeal_le_derivedSeries_one {Ω α ι : Type*} [Field Ω] (idx : ι × Fin 4 → α) :
    fourTupleIdeal Ω idx ≤ derivedSeries Ω (FreeClassTwo Ω α) 1 := by
  intro y hy
  rw [FreeClassTwo.mem_derivedSeries_one_iff]
  change y ∈ Submodule.span Ω (Set.range (fourTupleGen Ω idx)) at hy
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨k, rfl⟩ := h; simp [fourTupleGen]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

@[simp, grind =]
theorem mem_fourTupleIdeal_iff {Ω α ι : Type*} [Field Ω] (idx : ι × Fin 4 → α)
    (y : FreeClassTwo Ω α) :
    y ∈ fourTupleIdeal Ω idx ↔ y ∈ Submodule.span Ω (Set.range (fourTupleGen Ω idx)) :=
  Iff.rfl

/-- Each generator `fourTupleGen Ω idx k` belongs to `fourTupleIdeal Ω idx`. -/
theorem fourTupleGen_mem_fourTupleIdeal {Ω α ι : Type*} [Field Ω]
    (idx : ι × Fin 4 → α) (k : ι) :
    fourTupleGen Ω idx k ∈ fourTupleIdeal Ω idx :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Canonical `Ω`-basis of `fourTupleIdeal Ω idx` given by `fourTupleGen Ω idx`. -/
noncomputable def fourTupleIdealBasis {Ω α ι : Type*} [Field Ω] [LinearOrder α]
    (idx : ι × Fin 4 → α) (hidx : Function.Injective idx)
    (hord : ∀ k : ι, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3)) :
    Module.Basis ι Ω ↥(fourTupleIdeal Ω idx) :=
  let v : ι → ↥(fourTupleIdeal Ω idx) := fun k ↦
    ⟨fourTupleGen Ω idx k, fourTupleGen_mem_fourTupleIdeal idx k⟩
  have hv_li : LinearIndependent Ω v :=
    (linearIndependent_fourTupleGen idx hidx hord).of_comp
      (fourTupleIdeal Ω idx).toSubmodule.subtype
  have hv_sp : Submodule.span Ω (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span Ω (Set.range (fourTupleGen Ω idx)) := hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy'
    obtain ⟨c, hc⟩ := hy'
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, Subtype.ext ?_⟩
    change (fourTupleIdeal Ω idx).toSubmodule.subtype (c.sum fun i a ↦ a • v i) = y
    rw [Finsupp.sum, map_sum]
    simpa [v, Finsupp.sum] using hc
  Module.Basis.mk hv_li hv_sp.ge

private lemma cross_det_zero_aux {Ω α ι : Type*} [Field Ω] [LinearOrder α]
    (idx : ι × Fin 4 → α)
    {a b : FreeClassTwo Ω α}
    (hcoord : ∀ {i j : α}, i < j →
      (∀ m : ι, ¬ ((i = idx (m, 0) ∧ j = idx (m, 1)) ∨ (i = idx (m, 2) ∧ j = idx (m, 3)))) →
      a.fst i * b.fst j - a.fst j * b.fst i = 0)
    {p q : α} (hpq : p ≠ q)
    (hdisj : ∀ m : ι,
      ¬ ((p = idx (m, 0) ∧ q = idx (m, 1)) ∨ (p = idx (m, 2) ∧ q = idx (m, 3)) ∨
        (q = idx (m, 0) ∧ p = idx (m, 1)) ∨ (q = idx (m, 2) ∧ p = idx (m, 3)))) :
    a.fst p * b.fst q - a.fst q * b.fst p = 0 := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hcoord hlt fun m h ↦ hdisj m (h.elim Or.inl (fun hr ↦ Or.inr (Or.inl hr)))
  · have hqp := hcoord hgt fun m h ↦ hdisj m (h.elim (fun hl ↦ Or.inr (Or.inr (Or.inl hl)))
      (fun hr ↦ Or.inr (Or.inr (Or.inr hr))))
    have heq : a.fst p * b.fst q - a.fst q * b.fst p = -(a.fst q * b.fst p - a.fst p * b.fst q) :=
      by ring
    rw [heq, hqp, neg_zero]

private lemma single_pair_det_zero {Ω α : Type*} [Field Ω] [LinearOrder α]
    {u v i j : α} (hij : i < j) (huv : u < v) (huv_ne : ¬ (u = i ∧ v = j)) :
    (FreeClassTwo.gen Ω α u).fst i * (FreeClassTwo.gen Ω α v).fst j -
      (FreeClassTwo.gen Ω α u).fst j * (FreeClassTwo.gen Ω α v).fst i = 0 := by
  classical
  simp only [FreeClassTwo.fst_gen, Finsupp.single_apply]
  by_cases hui : u = i
  · have hvj : v ≠ j := fun h ↦ huv_ne ⟨hui, h⟩
    have huj : u ≠ j := by rw [hui]; exact hij.ne
    simp [hvj, huj]
  · by_cases huj : u = j
    · have hvi : v ≠ i := fun h ↦ by rw [h, huj] at huv; exact lt_asymm hij huv
      simp [hui, hvi]
    · simp [hui, huj]

private lemma fourTuple_coeff_eq {Ω α ι : Type*} [Field Ω] [LinearOrder α] [DecidableEq ι]
    (idx : ι × Fin 4 → α) {a b : FreeClassTwo Ω α} {γ : ι →₀ Ω}
    (hγ : (γ.sum fun m c ↦ c • fourTupleGen Ω idx m) = ⁅a, b⁆)
    {p q : α} (hpq : p < q) (k : ι)
    (heval : ∀ m : ι, exteriorPower.ιMultiDual Ω 2
        (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω))
        ⟨{p, q}, Finset.card_pair hpq.ne⟩ (fourTupleGen Ω idx m).snd =
      if m = k then 1 else 0) :
    a.fst p * b.fst q - a.fst q * b.fst p = γ k := by
  let s : Set.powersetCard α 2 := ⟨{p, q}, Finset.card_pair hpq.ne⟩
  have hv := congrArg (fun z : FreeClassTwo Ω α ↦
    exteriorPower.ιMultiDual Ω 2 (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω)) s z.snd)
    hγ
  rw [ιMultiDual_bracket_pair a b hpq, FreeClassTwo.snd_finsupp_sum, Finsupp.sum, map_sum] at hv
  have hsum : (∑ m ∈ γ.support, exteriorPower.ιMultiDual Ω 2
      (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω)) s
      (γ m • fourTupleGen Ω idx m).snd) = γ k := by
    simp only [FreeClassTwo.snd_smul, map_smul, smul_eq_mul, s, heval]
    by_cases hk : k ∈ γ.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [hm]
      · intro hnk; exact absurd hk hnk
    · rw [Finsupp.notMem_support_iff.mp hk]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m ≠ k := fun h ↦ hk (h ▸ hm)
      simp [hmk]
  exact hv.symm.trans hsum

/-- Plücker vanishing theorem: for any injective `4`-tuple indexing `idx : ι × Fin 4 → α`
satisfying `(k, 0) < (k, 1)` and `(k, 2) < (k, 3)`, `K(FreeClassTwo Ω α) ∩ fourTupleIdeal Ω idx
= {0}`, so `bracketSpanSubmodule Ω (FreeClassTwo Ω α) (fourTupleIdeal Ω idx).toSubmodule = ⊥`. -/
theorem bracketSpanSubmodule_fourTupleIdeal_eq_bot {Ω α ι : Type*} [Field Ω] [LinearOrder α]
    (idx : ι × Fin 4 → α) (hidx : Function.Injective idx)
    (hord : ∀ k : ι, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3)) :
    bracketSpanSubmodule Ω (FreeClassTwo Ω α) (fourTupleIdeal Ω idx).toSubmodule = ⊥ := by
  classical
  rw [bracketSpanSubmodule_def, Submodule.span_eq_bot]
  rintro l ⟨hlK, hlM⟩
  rw [LieAlgebra.mem_commutatorSet_iff] at hlK
  obtain ⟨a, b, rfl⟩ := hlK
  have hl_span : ⁅a, b⁆ ∈ Submodule.span Ω (Set.range (fourTupleGen Ω idx)) := hlM
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hl_span
  obtain ⟨γ, hγ⟩ := hl_span
  suffices hγ0 : γ = 0 by
    rw [hγ0, Finsupp.sum_zero_index] at hγ
    exact hγ.symm
  ext k
  have hcoord : ∀ {i j : α} (hij : i < j),
      (∀ m : ι, ¬ ((i = idx (m, 0) ∧ j = idx (m, 1)) ∨ (i = idx (m, 2) ∧ j = idx (m, 3)))) →
      a.fst i * b.fst j - a.fst j * b.fst i = 0 := by
    intro i j hij hdisj
    let s : Set.powersetCard α 2 := ⟨{i, j}, Finset.card_pair hij.ne⟩
    have hv := congrArg (fun z : FreeClassTwo Ω α ↦
      exteriorPower.ιMultiDual Ω 2 (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω)) s z.snd)
      hγ
    rw [ιMultiDual_bracket_pair a b hij] at hv
    have hsum0 : exteriorPower.ιMultiDual Ω 2
        (Finsupp.basisSingleOne : Module.Basis α Ω (α →₀ Ω)) s
        (γ.sum fun m c ↦ c • fourTupleGen Ω idx m).snd = 0 := by
      rw [FreeClassTwo.snd_finsupp_sum, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [FreeClassTwo.snd_smul, map_smul, fourTupleGen, FreeClassTwo.snd_add, map_add,
        ιMultiDual_bracket_pair _ _ hij, ιMultiDual_bracket_pair _ _ hij]
      have hp01 := single_pair_det_zero (Ω := Ω) hij (hord m).1
        fun h ↦ hdisj m (Or.inl ⟨h.1.symm, h.2.symm⟩)
      have hp23 := single_pair_det_zero (Ω := Ω) hij (hord m).2
        fun h ↦ hdisj m (Or.inr ⟨h.1.symm, h.2.symm⟩)
      rw [hp01, hp23, add_zero, smul_zero]
    exact hv.symm.trans hsum0
  have hleft : a.fst (idx (k, 0)) * b.fst (idx (k, 1)) -
      a.fst (idx (k, 1)) * b.fst (idx (k, 0)) = γ k :=
    fourTuple_coeff_eq idx hγ (hord k).1 k fun m ↦
      ιMultiDual_fourTupleGen_left idx hidx hord m k
  have hright : a.fst (idx (k, 2)) * b.fst (idx (k, 3)) -
      a.fst (idx (k, 3)) * b.fst (idx (k, 2)) = γ k :=
    fourTuple_coeff_eq idx hγ (hord k).2 k fun m ↦
      ιMultiDual_fourTupleGen_right idx hidx hord m k
  have hcross (pIdx qIdx : Fin 4) (hp01 : pIdx = 0 ∨ pIdx = 1) (hq23 : qIdx = 2 ∨ qIdx = 3) :
      a.fst (idx (k, pIdx)) * b.fst (idx (k, qIdx)) -
        a.fst (idx (k, qIdx)) * b.fst (idx (k, pIdx)) = 0 := by
    apply cross_det_zero_aux idx @hcoord
    · intro h; cases hidx h; omega
    · intro m h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · have h' := congrArg Prod.snd (hidx h2)
        dsimp at h'; rcases hq23 with rfl | rfl <;> exact absurd h' (by decide)
      · have h' := congrArg Prod.snd (hidx h1)
        dsimp at h'; rcases hp01 with rfl | rfl <;> exact absurd h' (by decide)
      · have h' := congrArg Prod.snd (hidx h1)
        dsimp at h'; rcases hq23 with rfl | rfl <;> exact absurd h' (by decide)
      · have h' := congrArg Prod.snd (hidx h2)
        dsimp at h'; rcases hp01 with rfl | rfl <;> exact absurd h' (by decide)
  have h02 := hcross 0 2 (Or.inl rfl) (Or.inl rfl)
  have h03 := hcross 0 3 (Or.inl rfl) (Or.inr rfl)
  rw [← hleft]
  exact det_eq_zero_of_cross_dets_zero h02 h03 (hleft.trans hright.symm)

private lemma lowerCentralSeries_two_quot_freeClassTwo_eq_bot {Ω α : Type*} [Field Ω]
    (M : LieIdeal Ω (FreeClassTwo Ω α)) :
    LieModule.lowerCentralSeries Ω (FreeClassTwo Ω α ⧸ M) (FreeClassTwo Ω α ⧸ M) 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ Ω, LieSubmodule.lie_eq_bot_iff]
  intro x _ y hy
  rw [LieModule.lowerCentralSeries_succ Ω, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, _, v, _, rfl⟩ := h
    obtain ⟨x', rfl⟩ := M.surjective_mkQ x
    obtain ⟨u', rfl⟩ := M.surjective_mkQ u
    obtain ⟨v', rfl⟩ := M.surjective_mkQ v
    rw [← M.mkQ.map_lie, ← M.mkQ.map_lie, FreeClassTwo.lie_lie_eq_zero, map_zero]
  | zero => simp
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [lie_smul, ha, smul_zero]

private lemma isLieAbelian_of_lowerCentralSeries_one_eq_bot {Ω L : Type*} [CommRing Ω]
    [LieRing L] [LieAlgebra Ω L] (hbot : LieModule.lowerCentralSeries Ω L L 1 = ⊥) :
    IsLieAbelian L := ⟨fun x y ↦ by
  have hmem : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries Ω L L 1 := by
    rw [LieModule.lowerCentralSeries_succ Ω, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hmem⟩

private lemma fourTupleIdx_injective {n d : ℕ}
    (idx : Fin n × Fin 4 → Fin d) (hdef : ∀ k a, (idx (k, a)).1 = 4 * k.1 + a.1) :
    Function.Injective idx := by
  rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h
  have hv := congrArg Fin.val h
  rw [hdef, hdef] at hv
  have ha₁ := a₁.isLt
  have ha₂ := a₂.isLt
  exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- For every field `Ω` and every natural number `n ≥ 1`, there exists a finite-dimensional
nilpotent Lie algebra `L` over `Ω` of nilpotency class `2` with `n ≤ dim_Ω B(L)`. -/
theorem exists_finiteDimensional_classTwo_finrank_bogomolov_ge.{u} (Ω : Type u) [Field Ω]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra Ω L),
      FiniteDimensional Ω L ∧
      LieModule.lowerCentralSeries Ω L L 2 = ⊥ ∧
      LieModule.lowerCentralSeries Ω L L 1 ≠ ⊥ ∧
      n ≤ Module.finrank Ω (ExteriorSquare.BogomolovMultiplier Ω L) := by
  let d := 4 * n + 1
  let idx : Fin n × Fin 4 → Fin d := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
  have hidx : Function.Injective idx := fourTupleIdx_injective idx fun _ _ ↦ rfl
  have hord : ∀ k : Fin n, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3) := fun k ↦
    ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  let M : LieIdeal Ω (FreeClassTwo Ω (Fin d)) := fourTupleIdeal Ω idx
  let L := FreeClassTwo Ω (Fin d) ⧸ M
  have _ : FiniteDimensional Ω L := Module.Finite.quotient _ _
  have hM_le_D : M ≤ derivedSeries Ω (FreeClassTwo Ω (Fin d)) 1 :=
    fourTupleIdeal_le_derivedSeries_one idx
  have hK_bot : bracketSpanSubmodule Ω (FreeClassTwo Ω (Fin d)) M.toSubmodule = ⊥ :=
    bracketSpanSubmodule_fourTupleIdeal_eq_bot idx hidx hord
  have hinf_eq : M ⊓ derivedSeries Ω (FreeClassTwo Ω (Fin d)) 1 = M := inf_eq_left.mpr hM_le_D
  let e1 : ExteriorSquare.BogomolovMultiplier Ω L ≃ₗ[Ω] bogomolovCohomology Ω L :=
    bogomolovMultiplierEquivBogomolovCohomology
  let e2 : bogomolovCohomology Ω L ≃ₗ[Ω] BogomolovExactRightQuot M :=
    bogomolovQuotEquivRightOfSubsingleton
      (subsingleton_bogomolovCohomology_freeClassTwo Ω (Fin d)) M
  let e3 : BogomolovExactRightQuot M ≃ₗ[Ω] ↥(M ⊓ derivedSeries Ω (FreeClassTwo Ω (Fin d)) 1) :=
    Submodule.quotEquivOfEqBot _ (by
      rw [hK_bot, Submodule.comap_bot, Submodule.ker_subtype])
  let e4 : ↥(M ⊓ derivedSeries Ω (FreeClassTwo Ω (Fin d)) 1) ≃ₗ[Ω] M :=
    LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule hinf_eq)
  have hdim_B : Module.finrank Ω (ExteriorSquare.BogomolovMultiplier Ω L) = n := by
    have hfinM : Module.finrank Ω M = n := by
      rw [Module.finrank_eq_card_basis (fourTupleIdealBasis idx hidx hord), Fintype.card_fin]
    rw [(e1.trans (e2.trans (e3.trans e4))).finrank_eq, hfinM]
  have hlcs2 : LieModule.lowerCentralSeries Ω L L 2 = ⊥ :=
    lowerCentralSeries_two_quot_freeClassTwo_eq_bot M
  have hlcs1 : LieModule.lowerCentralSeries Ω L L 1 ≠ ⊥ := by
    intro hbot
    have _ : IsLieAbelian L := isLieAbelian_of_lowerCentralSeries_one_eq_bot hbot
    have hsub : Subsingleton (ExteriorSquare.BogomolovMultiplier Ω L) :=
      ExteriorSquare.subsingleton_bogomolovMultiplier_of_isLieAbelian Ω L
    have h0 : Module.finrank Ω (ExteriorSquare.BogomolovMultiplier Ω L) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  exact ⟨L, inferInstance, inferInstance, inferInstance, hlcs2, hlcs1, hdim_B.ge⟩

end UnboundedDimensionThm1

/-! ### Concrete Joint Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete joint intended-domain non-vacuity witness: a finite-dimensional non-abelian class-`2`
rational Lie algebra `L` with `dim_ℚ B(L) = 1` and `Nontrivial (BogomolovMultiplier ℚ L)` and
`Nontrivial (bogomolovCohomology ℚ L)`. -/
theorem exists_nontrivial_finiteDimensional_classTwo_bogomolov_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L),
      FiniteDimensional ℚ L ∧
      LieModule.lowerCentralSeries ℚ L L 2 = ⊥ ∧
      LieModule.lowerCentralSeries ℚ L L 1 ≠ ⊥ ∧
      Nontrivial (ExteriorSquare.BogomolovMultiplier ℚ L) ∧
      Nontrivial (bogomolovCohomology ℚ L) := by
  let idx : Fin 1 × Fin 4 → Fin 5 := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
  have hidx : Function.Injective idx := fourTupleIdx_injective idx fun _ _ ↦ rfl
  have hord : ∀ k : Fin 1, idx (k, 0) < idx (k, 1) ∧ idx (k, 2) < idx (k, 3) := fun _ ↦
    ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  let M := fourTupleIdeal ℚ idx
  let L := FreeClassTwo ℚ (Fin 5) ⧸ M
  have _ : FiniteDimensional ℚ L := Module.Finite.quotient _ _
  have hM_le_D : M ≤ derivedSeries ℚ (FreeClassTwo ℚ (Fin 5)) 1 :=
    fourTupleIdeal_le_derivedSeries_one idx
  have hK_bot : bracketSpanSubmodule ℚ (FreeClassTwo ℚ (Fin 5)) M.toSubmodule = ⊥ :=
    bracketSpanSubmodule_fourTupleIdeal_eq_bot idx hidx hord
  let e1 : ExteriorSquare.BogomolovMultiplier ℚ L ≃ₗ[ℚ] bogomolovCohomology ℚ L :=
    bogomolovMultiplierEquivBogomolovCohomology
  let e2 : bogomolovCohomology ℚ L ≃ₗ[ℚ] BogomolovExactRightQuot M :=
    bogomolovQuotEquivRightOfSubsingleton
      (subsingleton_bogomolovCohomology_freeClassTwo ℚ (Fin 5)) M
  let e3 : BogomolovExactRightQuot M ≃ₗ[ℚ] ↥(M ⊓ derivedSeries ℚ (FreeClassTwo ℚ (Fin 5)) 1) :=
    Submodule.quotEquivOfEqBot _ (by
      rw [hK_bot, Submodule.comap_bot, Submodule.ker_subtype])
  let e4 : ↥(M ⊓ derivedSeries ℚ (FreeClassTwo ℚ (Fin 5)) 1) ≃ₗ[ℚ] M :=
    LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule (inf_eq_left.mpr hM_le_D))
  have hne0 : (⟨fourTupleGen ℚ idx 0, fourTupleGen_mem_fourTupleIdeal idx 0⟩ : M) ≠ 0 := by
    intro hz
    have h0 := congrArg Subtype.val hz
    have hli := linearIndependent_fourTupleGen (Ω := ℚ) idx hidx hord
    exact hli.ne_zero (0 : Fin 1) h0
  have hntM : Nontrivial M := ⟨⟨_, 0, hne0⟩⟩
  have hntB0 : Nontrivial (bogomolovCohomology ℚ L) := (e2.trans (e3.trans e4)).toEquiv.nontrivial
  have hntB : Nontrivial (ExteriorSquare.BogomolovMultiplier ℚ L) := e1.toEquiv.nontrivial
  have hlcs2 : LieModule.lowerCentralSeries ℚ L L 2 = ⊥ :=
    lowerCentralSeries_two_quot_freeClassTwo_eq_bot M
  have hlcs1 : LieModule.lowerCentralSeries ℚ L L 1 ≠ ⊥ := by
    intro hbot
    have _ : IsLieAbelian L := isLieAbelian_of_lowerCentralSeries_one_eq_bot hbot
    have _ : Subsingleton (ExteriorSquare.BogomolovMultiplier ℚ L) :=
      ExteriorSquare.subsingleton_bogomolovMultiplier_of_isLieAbelian ℚ L
    exact false_of_nontrivial_of_subsingleton
      (ExteriorSquare.BogomolovMultiplier ℚ L)
  exact ⟨L, inferInstance, inferInstance, inferInstance, hlcs2, hlcs1, hntB, hntB0⟩

end Witness

end Papers.arxiv_2301_01963
