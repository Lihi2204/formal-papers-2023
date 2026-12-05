module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.Subgroups

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Reachability and Controllability Sets of Discrete-Time Linear Control Systems

This module formalizes Section 2.2 and the general Baire-category accessibility characterization
of Section 3 of Cavalheiro, Santana, Cossich, and Ayala, *Controllability of discrete-time linear
systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* Translation decomposition `φ(k, g, u) = φ(k, 1, u) f₀^k(g)` (`Proposition prop52`);
* Structural properties 1–6 of reachable sets (`Proposition reachablesetprop`):
  `ℛ_k(1) = ℛ_{≤ k}(1)` for `k ≥ 1`, monotonicity `ℛ_{k₁}(1) ⊆ ℛ_{k₂}(1)` for `1 ≤ k₁ ≤ k₂`,
  right translation `ℛ_k(g) = ℛ_k(1) f₀^k(g)`, semigroup product
  `ℛ_{k₁ + k₂}(1) = ℛ_{k₁}(1) f₀^{k₁}(ℛ_{k₂}(1))`, forward trajectory invariance
  `φ(k, ℛ(g), u) ⊆ ℛ(g)`, and `1 ∈ interior (ℛ(1)) ↔ IsOpen (ℛ(1))`;
* Reversed-system duality `ℛ_k^*(1) = 𝒞_k(1)` and `𝒞_k^*(1) = ℛ_k(1)` (`Lemma setsinvsys`);
* Right-translation invariance `ℛ(1) g ⊆ ℛ(1)` when `f₀^(-k)(g) ∈ ℛ(1)` for all `k ∈ ℤ`
  (`Lemma AginA`), subgroup inclusion corollaries (`Corollary`, `Corollary corBinv`), and the
  general Baire-category accessibility characterization complementing `Proposition opennessofR`
  (`main.tex:956-957`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

section ReachabilityResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
  {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}

private theorem DiscreteControlSystem.traj_eq_of_eq_lt
    {M : Type*} [TopologicalSpace M] {V' : Type*} {U' : Set V'}
    (sys : DiscreteControlSystem M U') (k : ℕ) (x : M) {u v : ControlSeq U'}
    (h : ∀ j < k, u j = v j) : sys.traj k x u = sys.traj k x v := by
  induction k with
  | zero => simp only [DiscreteControlSystem.traj_zero]
  | succ m ihm =>
    rw [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_succ,
      ihm (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private theorem LinearControlSystem.traj_add
    (sys : LinearControlSystem I G U) (k l : ℕ) (g : G) (u : ControlSeq U) :
    sys.traj (k + l) g u = sys.traj k (sys.traj l g u) (shift l u) := by
  rw [sys.traj_def, sys.traj_def, sys.traj_def]
  exact sys.toDiscreteControlSystem.traj_add k l g u

/-- `Proposition prop52` (`main.tex:367-372`): `φ(k, g, u) = φ(k, 1, u) * f₀^k(g)`. -/
theorem LinearControlSystem.traj_eq_traj_one_mul_autNatPow
    (sys : LinearControlSystem I G U) (k : ℕ) (g : G) (u : ControlSeq U) :
    sys.traj k g u = sys.traj k 1 u * sys.autNatPow k g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LinearControlSystem.traj_succ, ih, sys.transl (u k).1 (u k).2, map_mul, ← mul_assoc,
      ← sys.transl (u k).1 (u k).2, LinearControlSystem.autNatPow_succ,
      LinearControlSystem.traj_succ]

/-- `Proposition reachablesetprop`, Item 1 (`main.tex:379`): `ℛ_k(1) = ℛ_{≤ k}(1)` for `k ≥ 1`. -/
theorem LinearControlSystem.reachableAt_one_eq_reachableUpTo
    (sys : LinearControlSystem I G U) {k : ℕ} (hk : 1 ≤ k) :
    sys.reachableAt k 1 = sys.reachableUpTo k 1 := by
  ext y
  rw [sys.reachableAt_def, sys.reachableUpTo_def]
  simp only [DiscreteControlSystem.mem_reachableAt_iff, DiscreteControlSystem.mem_reachableUpTo_iff,
    Set.mem_Icc]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨k, ⟨hk, le_rfl⟩, u, hu⟩, ?_⟩
  rintro ⟨t, ⟨_, htk⟩, u, rfl⟩
  let v : ControlSeq U := fun j ↦ if j < k - t then ⟨0, sys.zero_mem_U⟩ else u (j - (k - t))
  refine ⟨v, ?_⟩
  have hkt : t + (k - t) = k := Nat.add_sub_of_le htk
  have hv1 : sys.toDiscreteControlSystem.traj (k - t) 1 v = 1 := by
    have hzeq : sys.toDiscreteControlSystem.traj (k - t) 1 v =
        sys.toDiscreteControlSystem.traj (k - t) 1 sys.zeroControlSeq :=
      sys.toDiscreteControlSystem.traj_eq_of_eq_lt (k - t) 1
        (fun j hj ↦ by simp only [v, hj, ↓reduceIte, sys.zeroControlSeq_apply])
    rw [hzeq, ← sys.traj_def, sys.traj_one_zeroControlSeq]
  have hv2 : shift (k - t) v = u := by
    funext j
    simp only [shift_apply, v]
    rw [ite_eq_right_iff.mpr (fun (h : j + (k - t) < k - t) ↦ by omega)]
    congr 1; omega
  rw [← hkt, DiscreteControlSystem.traj_add, hv1, hv2]

/-- `Proposition reachablesetprop`, Item 2 (`main.tex:380`): `ℛ_{k₁}(1) ⊆ ℛ_{k₂}(1)` for
`1 ≤ k₁ ≤ k₂`. -/
theorem LinearControlSystem.reachableAt_one_mono
    (sys : LinearControlSystem I G U) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    sys.reachableAt k₁ 1 ⊆ sys.reachableAt k₂ 1 := by
  rw [sys.reachableAt_one_eq_reachableUpTo hk₁,
    sys.reachableAt_one_eq_reachableUpTo (hk₁.trans hle),
    sys.reachableUpTo_def, sys.reachableUpTo_def]
  intro y hy
  simp only [DiscreteControlSystem.mem_reachableUpTo_iff, Set.mem_Icc] at hy ⊢
  obtain ⟨t, ht, hy'⟩ := hy
  exact ⟨t, ⟨ht.1, ht.2.trans hle⟩, hy'⟩

/-- `Proposition reachablesetprop`, Item 3 (`main.tex:381`): `ℛ_k(g) = ℛ_k(1) * f₀^k(g)`. -/
theorem LinearControlSystem.reachableAt_eq_image_mul_autNatPow
    (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    sys.reachableAt k g = (fun x ↦ x * sys.autNatPow k g) '' sys.reachableAt k 1 := by
  ext y
  rw [sys.reachableAt_def, sys.reachableAt_def]
  simp only [DiscreteControlSystem.mem_reachableAt_iff, Set.mem_image, ← sys.traj_def]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨sys.traj k 1 u, ⟨u, rfl⟩,
      (sys.traj_eq_traj_one_mul_autNatPow k g u).symm.trans hu⟩, ?_⟩
  rintro ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, sys.traj_eq_traj_one_mul_autNatPow k g u⟩

/-- `Proposition reachablesetprop`, Item 4 (`main.tex:382`):
`ℛ_{k₁ + k₂}(1) = ℛ_{k₁}(1) * f₀^{k₁}(ℛ_{k₂}(1))`. -/
theorem LinearControlSystem.reachableAt_one_add
    (sys : LinearControlSystem I G U) (k₁ k₂ : ℕ) :
    sys.reachableAt (k₁ + k₂) 1 =
      (sys.reachableAt k₁ 1) * (sys.autNatPow k₁ '' sys.reachableAt k₂ 1) := by
  ext y
  rw [sys.reachableAt_def, sys.reachableAt_def, sys.reachableAt_def]
  simp only [DiscreteControlSystem.mem_reachableAt_iff, Set.mem_mul, Set.mem_image, ← sys.traj_def]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
  · refine ⟨sys.traj k₁ 1 (shift k₂ u), ⟨shift k₂ u, rfl⟩,
      sys.autNatPow k₁ (sys.traj k₂ 1 u), ⟨sys.traj k₂ 1 u, ⟨u, rfl⟩, rfl⟩, ?_⟩
    rw [← hu, sys.traj_add, sys.traj_eq_traj_one_mul_autNatPow k₁ (sys.traj k₂ 1 u) (shift k₂ u)]
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    let w : ControlSeq U := fun j ↦ if j < k₂ then v j else u (j - k₂)
    refine ⟨w, ?_⟩
    have hw1 : sys.traj k₂ 1 w = sys.traj k₂ 1 v := by
      rw [sys.traj_def, sys.traj_def]
      exact sys.toDiscreteControlSystem.traj_eq_of_eq_lt k₂ 1 (fun j hj ↦ by simp [w, hj])
    have hw2 : shift k₂ w = u := by
      funext j
      simp only [shift_apply, w]
      rw [ite_eq_right_iff.mpr (fun (h : j + k₂ < k₂) ↦ by omega)]
      congr 1; omega
    rw [sys.traj_add, hw1, hw2, sys.traj_eq_traj_one_mul_autNatPow]

/-- `Proposition reachablesetprop`, Item 4 (second equality, `main.tex:382`):
`ℛ_{k₁ + k₂}(1) = ℛ_{k₂}(1) * f₀^{k₂}(ℛ_{k₁}(1))`. -/
theorem LinearControlSystem.reachableAt_one_add_comm
    (sys : LinearControlSystem I G U) (k₁ k₂ : ℕ) :
    sys.reachableAt (k₁ + k₂) 1 =
      (sys.reachableAt k₂ 1) * (sys.autNatPow k₂ '' sys.reachableAt k₁ 1) := by
  rw [Nat.add_comm k₁ k₂]
  exact sys.reachableAt_one_add k₂ k₁

/-- `Proposition reachablesetprop`, Item 5 (`main.tex:383-386`): `φ(k, ℛ(g), u) ⊆ ℛ(g)`. -/
theorem LinearControlSystem.traj_image_reachable_subset
    (sys : LinearControlSystem I G U) (k : ℕ) (g : G) (u : ControlSeq U) :
    (fun x ↦ sys.traj k x u) '' sys.reachable g ⊆ sys.reachable g := by
  rw [Set.image_subset_iff]
  intro h hh
  rw [Set.mem_preimage]
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hh ⊢
  obtain ⟨t, _, hy⟩ := hh
  rw [DiscreteControlSystem.mem_reachableAt_iff] at hy
  obtain ⟨v, rfl⟩ := hy
  let w : ControlSeq U := fun j ↦ if j < t then v j else u (j - t)
  refine ⟨k + t, by omega, ?_⟩
  rw [DiscreteControlSystem.mem_reachableAt_iff]
  refine ⟨w, ?_⟩
  have hw1 : sys.toDiscreteControlSystem.traj t g w = sys.toDiscreteControlSystem.traj t g v :=
    sys.toDiscreteControlSystem.traj_eq_of_eq_lt t g (fun j hj ↦ by simp [w, hj])
  have hw2 : shift t w = u := by
    funext j
    simp only [shift_apply, w]
    rw [ite_eq_right_iff.mpr (fun (h : j + t < t) ↦ by omega)]
    congr 1; omega
  rw [← sys.traj_def, sys.traj_def, DiscreteControlSystem.traj_add, hw1, hw2, ← sys.traj_def]

/-- `Proposition reachablesetprop`, Item 6 (`main.tex:387`):
`1 ∈ interior (ℛ(1)) ↔ IsOpen (ℛ(1))`. -/
theorem LinearControlSystem.one_mem_interior_reachable_iff_isOpen
    (sys : LinearControlSystem I G U) :
    (1 : G) ∈ interior (sys.reachable 1) ↔ IsOpen (sys.reachable 1) := by
  refine ⟨fun h1 ↦ ?_, fun hopen ↦ ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro g hg
    rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hg
    obtain ⟨t, _, hy⟩ := hg
    rw [DiscreteControlSystem.mem_reachableAt_iff] at hy
    obtain ⟨u, rfl⟩ := hy
    have hnhds : sys.reachable 1 ∈ 𝓝 (1 : G) := mem_interior_iff_mem_nhds.mp h1
    have himg : (sys.homeomorphTraj t u) '' sys.reachable 1 ∈
        𝓝 ((sys.homeomorphTraj t u) 1) :=
      (sys.homeomorphTraj t u).isOpenMap.image_mem_nhds hnhds
    rw [sys.homeomorphTraj_apply] at himg
    rw [← sys.traj_def]
    refine Filter.mem_of_superset himg ?_
    rintro _ ⟨x, hx, rfl⟩
    exact sys.traj_image_reachable_subset t 1 u ⟨x, hx, (sys.homeomorphTraj_apply t u x).symm⟩
  · rw [hopen.interior_eq]
    exact sys.one_mem_reachable

private theorem LinearControlSystem.homeomorphTraj_symm_eq_reverse_traj
    (sys : LinearControlSystem I G U) (m : ℕ) (u : ControlSeq U) (x : G) :
    (sys.homeomorphTraj m u).symm x =
      sys.reverse.traj m x (fun j ↦ u (m - 1 - j)) := by
  induction m generalizing u x with
  | zero =>
    have h0 : sys.homeomorphTraj 0 u = Homeomorph.refl G := by
      ext z; rw [sys.homeomorphTraj_apply, LinearControlSystem.traj_zero]; rfl
    rw [h0, LinearControlSystem.traj_zero]
    rfl
  | succ m ihm =>
    have hsplit : sys.homeomorphTraj (m + 1) u =
        (sys.homeomorphStep (u 0).1 (u 0).2).trans (sys.homeomorphTraj m (shift 1 u)) := by
      ext g
      rw [Homeomorph.trans_apply, sys.homeomorphTraj_apply, sys.homeomorphTraj_apply,
        sys.homeomorphStep_apply, sys.traj_add,
        LinearControlSystem.traj_succ, LinearControlSystem.traj_zero]
    rw [hsplit, Homeomorph.symm_trans_apply, ihm (shift 1 u) x, LinearControlSystem.traj_succ]
    have hseq :
        sys.reverse.traj m x (fun j ↦ shift 1 u (m - 1 - j)) =
        sys.reverse.traj m x (fun j ↦ u (m + 1 - 1 - j)) := by
      rw [sys.reverse.traj_def, sys.reverse.traj_def]
      exact sys.reverse.toDiscreteControlSystem.traj_eq_of_eq_lt m _ fun j hj ↦ by
        simp only [shift_apply]
        congr 1; omega
    rw [hseq, sys.homeomorphStep_symm_apply, sys.reverse_f_apply]
    exact congrArg
      (fun idx ↦ sys.f₀.symm
        ((sys.f 1 (u idx).1)⁻¹ * sys.reverse.traj m x (fun j ↦ u (m + 1 - 1 - j))))
      (show 0 = m + 1 - 1 - m by omega)

private theorem LinearControlSystem.reverse_traj_double_rev
    (sys : LinearControlSystem I G U) (k : ℕ) (x : G) (v : ControlSeq U) :
    sys.reverse.traj k x (fun j ↦ v (k - 1 - (k - 1 - j))) = sys.reverse.traj k x v := by
  rw [sys.reverse.traj_def, sys.reverse.traj_def]
  exact sys.reverse.toDiscreteControlSystem.traj_eq_of_eq_lt k x fun j hj ↦ by
    congr 1; omega

/-- `Lemma setsinvsys` (`main.tex:478-500`): `ℛ_k^*(1) = 𝒞_k(1)`. -/
theorem LinearControlSystem.reverse_reachableAt_one
    (sys : LinearControlSystem I G U) (k : ℕ) :
    sys.reverse.reachableAt k 1 = sys.controllableAt k 1 := by
  ext g
  rw [sys.reverse.reachableAt_def, sys.controllableAt_def]
  simp only [DiscreteControlSystem.mem_reachableAt_iff,
    DiscreteControlSystem.mem_controllableAt_iff, ← sys.reverse.traj_def, ← sys.traj_def]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let u : ControlSeq U := fun j ↦ v (k - 1 - j)
    refine ⟨u, ?_⟩
    have hsymm := sys.homeomorphTraj_symm_eq_reverse_traj k u 1
    change (sys.homeomorphTraj k u).symm 1 =
      sys.reverse.traj k 1 (fun j ↦ v (k - 1 - (k - 1 - j))) at hsymm
    rw [sys.reverse_traj_double_rev, hv] at hsymm
    rw [← sys.homeomorphTraj_apply, ← hsymm, Homeomorph.apply_symm_apply]
  · refine ⟨fun j ↦ u (k - 1 - j), ?_⟩
    rw [← sys.homeomorphTraj_symm_eq_reverse_traj, ← hu, ← sys.homeomorphTraj_apply,
      Homeomorph.symm_apply_apply]

/-- `Lemma setsinvsys` (`main.tex:478-500`): `𝒞_k^*(1) = ℛ_k(1)`. -/
theorem LinearControlSystem.reverse_controllableAt_one
    (sys : LinearControlSystem I G U) (k : ℕ) :
    sys.reverse.controllableAt k 1 = sys.reachableAt k 1 := by
  ext g
  rw [sys.reverse.controllableAt_def, sys.reachableAt_def]
  simp only [DiscreteControlSystem.mem_controllableAt_iff,
    DiscreteControlSystem.mem_reachableAt_iff, ← sys.reverse.traj_def, ← sys.traj_def]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨fun j ↦ v (k - 1 - j), ?_⟩
    have hsymm := sys.homeomorphTraj_symm_eq_reverse_traj k (fun j ↦ v (k - 1 - j)) g
    rw [sys.reverse_traj_double_rev, hv] at hsymm
    rw [← sys.homeomorphTraj_apply, ← hsymm, Homeomorph.apply_symm_apply]
  · refine ⟨fun j ↦ u (k - 1 - j), ?_⟩
    rw [← sys.homeomorphTraj_symm_eq_reverse_traj, ← hu, ← sys.homeomorphTraj_apply,
      Homeomorph.symm_apply_apply]

/-- `Lemma setsinvsys` (`main.tex:478-500`): `ℛ^*(1) = 𝒞(1)`. -/
theorem LinearControlSystem.reverse_reachable_one
    (sys : LinearControlSystem I G U) :
    sys.reverse.reachable 1 = sys.controllable 1 := by
  ext g
  rw [sys.reverse.reachable_def, sys.controllable_def]
  simp only [DiscreteControlSystem.mem_reachable_iff, DiscreteControlSystem.mem_controllable_iff,
    ← sys.reverse.reachableAt_def, ← sys.controllableAt_def, sys.reverse_reachableAt_one]

/-- `Lemma setsinvsys` (`main.tex:478-500`): `𝒞^*(1) = ℛ(1)`. -/
theorem LinearControlSystem.reverse_controllable_one
    (sys : LinearControlSystem I G U) :
    sys.reverse.controllable 1 = sys.reachable 1 := by
  ext g
  rw [sys.reverse.controllable_def, sys.reachable_def]
  simp only [DiscreteControlSystem.mem_reachable_iff, DiscreteControlSystem.mem_controllable_iff,
    ← sys.reverse.controllableAt_def, ← sys.reachableAt_def, sys.reverse_controllableAt_one]

/-- Dual of `Proposition reachablesetprop`, Item 6: `1 ∈ interior (𝒞(1)) ↔ IsOpen (𝒞(1))`. -/
theorem LinearControlSystem.one_mem_interior_controllable_iff_isOpen
    (sys : LinearControlSystem I G U) :
    (1 : G) ∈ interior (sys.controllable 1) ↔ IsOpen (sys.controllable 1) := by
  rw [← sys.reverse_reachable_one]
  exact sys.reverse.one_mem_interior_reachable_iff_isOpen

/-- `Lemma AginA` (`main.tex:504-525`): if `g ∈ ℛ(1)` and `f₀^(-k)(g) ∈ ℛ(1)` for all `k ∈ ℤ`,
then `ℛ(1) * g ⊆ ℛ(1)` (the hypothesis `∀ k : ℤ, f₀^k(g) ∈ ℛ(1)` is equivalent). -/
theorem LinearControlSystem.mul_mem_reachable_one_of_forall_autPow
    (sys : LinearControlSystem I G U) {g : G}
    (hg_all : ∀ k : ℤ, sys.autPow k g ∈ sys.reachable 1) :
    (fun x ↦ x * g) '' sys.reachable 1 ⊆ sys.reachable 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hx
  obtain ⟨k, hk1, hxk⟩ := hx
  rw [DiscreteControlSystem.mem_reachableAt_iff] at hxk
  obtain ⟨u, rfl⟩ := hxk
  have hneg := hg_all (-(k : ℤ))
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hneg
  obtain ⟨l, _, hgl⟩ := hneg
  rw [DiscreteControlSystem.mem_reachableAt_iff] at hgl
  obtain ⟨v, hv⟩ := hgl
  let w : ControlSeq U := fun j ↦ if j < l then v j else u (j - l)
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff]
  refine ⟨k + l, by omega, ?_⟩
  rw [DiscreteControlSystem.mem_reachableAt_iff]
  refine ⟨w, ?_⟩
  have hw1 : sys.toDiscreteControlSystem.traj l 1 w = sys.toDiscreteControlSystem.traj l 1 v :=
    sys.toDiscreteControlSystem.traj_eq_of_eq_lt l 1 (fun j hj ↦ by simp [w, hj])
  have hw2 : shift l w = u := by
    funext j
    simp only [shift_apply, w]
    rw [ite_eq_right_iff.mpr (fun (h : j + l < l) ↦ by omega)]
    congr 1; omega
  rw [DiscreteControlSystem.traj_add, hw1, hw2, hv, ← sys.traj_def, ← sys.traj_def,
    sys.traj_eq_traj_one_mul_autNatPow,
    ← sys.autPow_natCast, ← sys.autPow_add, add_neg_cancel, sys.autPow_zero]

private theorem LinearControlSystem.autNatPow_symm_succ
    (sys : LinearControlSystem I G U) (m : ℕ) (x : G) :
    (sys.autNatPow (m + 2)).symm x = (sys.autNatPow (m + 1)).symm (sys.f₀.symm x) := by
  apply (sys.autNatPow (m + 2)).injective
  rw [(sys.autNatPow (m + 2)).apply_symm_apply, sys.autNatPow_succ (m + 1),
    (sys.autNatPow (m + 1)).apply_symm_apply, sys.f₀.apply_symm_apply]

private theorem LinearControlSystem.reachable_one_of_closure_autPow
    (sys : LinearControlSystem I G U) {S : Set G}
    (hS_symm : ∀ x ∈ S, x⁻¹ ∈ S)
    (hS : ∀ x ∈ S, ∀ k : ℤ, sys.autPow k x ∈ sys.reachable 1) :
    (Subgroup.closure S : Set G) ⊆ sys.reachable 1 := by
  have hclosed : ∀ g ∈ Subgroup.closure S,
      (∀ k : ℤ, sys.autPow k g ∈ sys.reachable 1) ∧
        (∀ k : ℤ, sys.autPow k g⁻¹ ∈ sys.reachable 1) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨hS x hx, hS x⁻¹ (hS_symm x hx)⟩
    | one => refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [sys.one_mem_reachable]
    | mul a b _ _ iha ihb =>
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [map_mul]
        have h_all : ∀ m : ℤ, sys.autPow m (sys.autPow k b) ∈ sys.reachable 1 := fun m ↦ by
          rw [← sys.autPow_add]; exact ihb.1 (m + k)
        exact sys.mul_mem_reachable_one_of_forall_autPow h_all ⟨sys.autPow k a, iha.1 k, rfl⟩
      · rw [mul_inv_rev, map_mul]
        have h_all : ∀ m : ℤ, sys.autPow m (sys.autPow k a⁻¹) ∈ sys.reachable 1 := fun m ↦ by
          rw [← sys.autPow_add]; exact iha.2 (m + k)
        exact sys.mul_mem_reachable_one_of_forall_autPow h_all ⟨sys.autPow k b⁻¹, ihb.2 k, rfl⟩
    | inv a _ iha => exact ⟨iha.2, by simpa using iha.1⟩
  intro g hg
  simpa using (hclosed g hg).1 0

/-- `Corollary` (`main.tex:532-536`): if `H` is generated by `exp '' 𝔥` for a `df₀`-invariant
Lie subalgebra `𝔥` such that `exp X ∈ ℛ(1)` for all `X ∈ 𝔥`, then `H ⊆ ℛ(1)`. -/
theorem LinearControlSystem.subgroup_subset_reachable_one_of_closure_lieExp
    (sys : LinearControlSystem I G U) (H : Subgroup G)
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (hH_gen : H = Subgroup.closure (lieExp (I := I) '' (𝔥 : Set (LeftInvariantDerivation I G))))
    (h𝔥_inv : ∀ X ∈ 𝔥, _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ X ∈ 𝔥 ∧
      (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).symm X ∈ 𝔥)
    (hexp : ∀ X ∈ 𝔥, lieExp (I := I) X ∈ sys.reachable 1) :
    (H : Set G) ⊆ sys.reachable 1 := by
  have hpow_comm : ∀ (m : ℕ) (x : G), sys.f₀ (sys.autNatPow m x) = sys.autNatPow m (sys.f₀ x) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ihm => intro x; rw [sys.autNatPow_succ, ihm, ← sys.autNatPow_succ]
  have hpow_𝔥 : ∀ (k : ℤ) {X : LeftInvariantDerivation I G}, X ∈ 𝔥 →
      sys.autPow k (lieExp (I := I) X) ∈ sys.reachable 1 := by
    intro k
    rcases k with (m | m)
    · induction m with
      | zero => intro X hX; simpa using hexp X hX
      | succ m ihm =>
        intro X hX
        rw [Int.ofNat_eq_natCast, sys.autPow_natCast, sys.autNatPow_succ, hpow_comm,
          map_lieExp_lieAut I sys.f₀]
        simpa using ihm (h𝔥_inv X hX).1
    · induction m with
      | zero =>
        intro X hX
        rw [sys.autPow_negSucc, sys.autNatPow_one, map_lieExp_lieAut I sys.f₀.symm, ← lieAut_symm]
        exact hexp _ (h𝔥_inv X hX).2
      | succ m ihm =>
        intro X hX
        rw [sys.autPow_negSucc, sys.autNatPow_symm_succ, map_lieExp_lieAut I sys.f₀.symm,
          ← lieAut_symm]
        simpa [sys.autPow_negSucc] using ihm (h𝔥_inv X hX).2
  rw [hH_gen]
  refine sys.reachable_one_of_closure_autPow ?_ ?_
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, 𝔥.neg_mem hX, lieExp_neg X⟩
  · rintro _ ⟨X, hX, rfl⟩ k
    exact hpow_𝔥 k hX

/-- `Corollary corBinv` (`main.tex:538-542`): if `B ⊆ H ∩ ℛ(1)` is a neighborhood of `1` in a
connected subgroup `H` invariant under `f₀` and `f₀⁻¹`, then `H` is `f₀`-invariant and
`H ⊆ ℛ(1)`. -/
theorem LinearControlSystem.subgroup_invariant_and_subset_reachable_one_of_nhds
    (sys : LinearControlSystem I G U) (H : Subgroup G) [ConnectedSpace H]
    {B : Set G} (hB_sub : B ⊆ (H : Set G) ∩ sys.reachable 1)
    (hB_nhds : (Subtype.val ⁻¹' B : Set H) ∈ 𝓝 (1 : H))
    (hB_fwd : sys.f₀ '' B ⊆ B) (hB_bwd : sys.f₀.symm '' B ⊆ B) :
    H.map sys.f₀.toMonoidHom = H ∧ (H : Set G) ⊆ sys.reachable 1 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let B' : Set G := B ∩ (Inv.inv ⁻¹' B)
  have hB'_nhds : (Subtype.val ⁻¹' B' : Set H) ∈ 𝓝 (1 : H) := by
    rw [Set.preimage_inter]
    refine Filter.inter_mem hB_nhds ?_
    have h1inv : ContinuousAt (fun x : H ↦ x⁻¹) (1 : H) := continuous_inv.continuousAt
    exact h1inv.preimage_mem_nhds (by have h1 : (1 : H)⁻¹ = 1 := inv_one; rwa [h1])
  have hB'_sub : B' ⊆ (H : Set G) ∩ sys.reachable 1 := fun b hb ↦ hB_sub hb.1
  have hB'_symm : ∀ b ∈ B', b⁻¹ ∈ B' := fun b hb ↦ ⟨hb.2, by simpa using hb.1⟩
  have hB'_fwd : sys.f₀ '' B' ⊆ B' := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨hB_fwd ⟨b, hb.1, rfl⟩, ?_⟩
    rw [Set.mem_preimage, ← map_inv]; exact hB_fwd ⟨b⁻¹, hb.2, rfl⟩
  have hB'_bwd : sys.f₀.symm '' B' ⊆ B' := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨hB_bwd ⟨b, hb.1, rfl⟩, ?_⟩
    rw [Set.mem_preimage, ← map_inv]; exact hB_bwd ⟨b⁻¹, hb.2, rfl⟩
  have hgenH : Subgroup.closure (Subtype.val ⁻¹' B' : Set H) = ⊤ :=
    Subgroup.closure_eq_top_of_mem_nhds_one hB'_nhds
  have hH_eq : H = Subgroup.closure B' := by
    apply le_antisymm
    · suffices ∀ y : H, y.1 ∈ Subgroup.closure B' from fun g hg ↦ this ⟨g, hg⟩
      intro y
      have hmem : y ∈ Subgroup.closure (Subtype.val ⁻¹' B' : Set H) := by rw [hgenH]; trivial
      induction hmem using Subgroup.closure_induction with
      | mem x hx => exact Subgroup.subset_closure hx
      | one => exact (Subgroup.closure B').one_mem
      | mul x y _ _ ihx ihy => exact (Subgroup.closure B').mul_mem ihx ihy
      | inv x _ ihx => exact (Subgroup.closure B').inv_mem ihx
    · rw [Subgroup.closure_le]; exact fun b hb ↦ (hB'_sub hb).1
  have hB'_eq : sys.f₀ '' B' = B' :=
    le_antisymm hB'_fwd fun b hb ↦ ⟨sys.f₀.symm b, hB'_bwd ⟨b, hb, rfl⟩, sys.f₀.apply_symm_apply b⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hH_eq]
    rw [MonoidHom.map_closure]
    change Subgroup.closure (sys.f₀ '' B') = H
    rw [hB'_eq, ← hH_eq]
  · rw [hH_eq]
    refine sys.reachable_one_of_closure_autPow hB'_symm fun b hb k ↦ (hB'_sub ?_).2
    rcases k with (m | m)
    · induction m with
      | zero => simpa using hb
      | succ m ihm =>
        rw [Int.ofNat_eq_natCast, sys.autPow_natCast, sys.autNatPow_succ]
        exact hB'_fwd ⟨_, by simpa using ihm, rfl⟩
    · induction m generalizing b with
      | zero =>
        rw [sys.autPow_negSucc, sys.autNatPow_one]
        exact hB'_bwd ⟨b, hb, rfl⟩
      | succ m ihm =>
        rw [sys.autPow_negSucc, sys.autNatPow_symm_succ]
        simpa [sys.autPow_negSucc] using ihm _ (hB'_bwd ⟨b, hb, rfl⟩)

/-- General Baire-category accessibility criterion complementing `Proposition opennessofR`
(`main.tex:956-957`): if `ℛ(1)` and `𝒞(1)` are open, then the linear system is accessible
(`∀ g, (interior (ℛ(g))).Nonempty ∧ (interior (𝒞(g))).Nonempty`), proved via the Baire Category
Theorem on `ℛ_k(1)` and `𝒞_k(1)`. -/
theorem LinearControlSystem.isOpen_reachable_and_controllable_imp_isAccessible
    (sys : LinearControlSystem I G U)
    (hR : IsOpen (sys.reachable 1)) (hC : IsOpen (sys.controllable 1)) :
    sys.IsAccessible := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have : BaireSpace G := BaireSpace.of_t2Space_locallyCompactSpace
  have hint_pos : ∀ (sys' : LinearControlSystem I G U),
      IsOpen (sys'.reachable 1) → ∀ g : G, (interior (sys'.reachable g)).Nonempty := by
    intro sys' hopen g
    have hbaire : BaireSpace (sys'.reachable 1) := hopen.baireSpace
    have hnonempty : Nonempty (sys'.reachable 1) := ⟨⟨1, sys'.one_mem_reachable⟩⟩
    have hunion : (⋃ k : ℕ, (Subtype.val ⁻¹' sys'.reachableAt (k + 1) 1 :
        Set (sys'.reachable 1))) = Set.univ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      rw [sys'.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hx
      obtain ⟨k, hk1, hxk⟩ := hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [← sys'.reachableAt_def] at hxk
      exact ⟨m, hxk⟩
    obtain ⟨k, ⟨y₀, hy₀⟩⟩ := nonempty_interior_of_iUnion_of_closed
      (fun k : ℕ ↦ (sys'.isCompact_reachableAt (k + 1) 1).isClosed.preimage continuous_subtype_val)
      hunion
    have hopen_img : IsOpen (Subtype.val ''
        interior (Subtype.val ⁻¹' sys'.reachableAt (k + 1) 1 : Set (sys'.reachable 1))) :=
      hopen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    have hsub_img : Subtype.val ''
        interior (Subtype.val ⁻¹' sys'.reachableAt (k + 1) 1 : Set (sys'.reachable 1)) ⊆
        sys'.reachableAt (k + 1) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact (interior_subset hz : z ∈ Subtype.val ⁻¹' sys'.reachableAt (k + 1) 1)
    have hne_at1 : (interior (sys'.reachableAt (k + 1) 1)).Nonempty :=
      ⟨y₀.1, interior_maximal hsub_img hopen_img ⟨y₀, hy₀, rfl⟩⟩
    obtain ⟨w₀, hw₀⟩ := hne_at1
    let R_g : G ≃ₜ G := Homeomorph.mulRight (sys'.autNatPow (k + 1) g)
    have himg_atg : R_g '' sys'.reachableAt (k + 1) 1 = sys'.reachableAt (k + 1) g := by
      rw [sys'.reachableAt_eq_image_mul_autNatPow (k + 1) g]
      ext x; simp [R_g]
    have hopen_atg : IsOpen (R_g '' interior (sys'.reachableAt (k + 1) 1)) :=
      R_g.isOpenMap _ isOpen_interior
    have hsub_atg : R_g '' interior (sys'.reachableAt (k + 1) 1) ⊆ sys'.reachable g := by
      intro z hz
      rw [sys'.reachable_def, DiscreteControlSystem.mem_reachable_iff]
      refine ⟨k + 1, by omega, ?_⟩
      rw [← sys'.reachableAt_def, ← himg_atg]
      exact Set.image_mono interior_subset hz
    exact ⟨R_g w₀, interior_maximal hsub_atg hopen_atg ⟨w₀, hw₀, rfl⟩⟩
  rw [sys.isAccessible_def, DiscreteControlSystem.isAccessible_def,
    DiscreteControlSystem.isForwardAccessible_def, DiscreteControlSystem.isBackwardAccessible_def]
  simp only [← sys.reachable_def, ← sys.controllable_def]
  refine ⟨hint_pos sys hR, fun g ↦ ?_⟩
  have hbaireC : BaireSpace (sys.controllable 1) := hC.baireSpace
  have hnonemptyC : Nonempty (sys.controllable 1) := ⟨⟨1, sys.one_mem_controllable⟩⟩
  have hunionC : (⋃ k : ℕ, (Subtype.val ⁻¹' sys.controllableAt (k + 1) 1 :
      Set (sys.controllable 1))) = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    rw [sys.controllable_def, DiscreteControlSystem.mem_controllable_iff] at hx
    obtain ⟨k, hk1, hxk⟩ := hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [← sys.controllableAt_def] at hxk
    exact ⟨m, hxk⟩
  obtain ⟨k, ⟨y₀, hy₀⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun k : ℕ ↦ (sys.isCompact_controllableAt (k + 1) 1).isClosed.preimage continuous_subtype_val)
    hunionC
  have hopen_imgC : IsOpen (Subtype.val ''
      interior (Subtype.val ⁻¹' sys.controllableAt (k + 1) 1 : Set (sys.controllable 1))) :=
    hC.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hsub_imgC : Subtype.val ''
      interior (Subtype.val ⁻¹' sys.controllableAt (k + 1) 1 : Set (sys.controllable 1)) ⊆
      sys.controllableAt (k + 1) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset hz : z ∈ Subtype.val ⁻¹' sys.controllableAt (k + 1) 1)
  obtain ⟨w₀, hw₀⟩ : (interior (sys.controllableAt (k + 1) 1)).Nonempty :=
    ⟨y₀.1, interior_maximal hsub_imgC hopen_imgC ⟨y₀, hy₀, rfl⟩⟩
  let R_c : G ≃ₜ G := Homeomorph.mulRight ((sys.autNatPow (k + 1)).symm g)
  have himg_atc : R_c '' sys.controllableAt (k + 1) 1 ⊆ sys.controllableAt (k + 1) g := by
    rintro _ ⟨x, hx, rfl⟩
    rw [sys.controllableAt_def, DiscreteControlSystem.mem_controllableAt_iff] at hx ⊢
    simp only [← sys.traj_def] at hx ⊢
    obtain ⟨u, hu⟩ := hx
    refine ⟨u, ?_⟩
    rw [sys.traj_eq_traj_one_mul_autNatPow]
    change sys.traj (k + 1) 1 u * (sys.autNatPow (k + 1)) (x * (sys.autNatPow (k + 1)).symm g) = g
    rw [map_mul, (sys.autNatPow (k + 1)).apply_symm_apply,
      ← mul_assoc, ← sys.traj_eq_traj_one_mul_autNatPow, hu, one_mul]
  have hopen_atc : IsOpen (R_c '' interior (sys.controllableAt (k + 1) 1)) :=
    R_c.isOpenMap _ isOpen_interior
  have hsub_atc : R_c '' interior (sys.controllableAt (k + 1) 1) ⊆ sys.controllable g := by
    intro z hz
    rw [sys.controllable_def, DiscreteControlSystem.mem_controllable_iff]
    refine ⟨k + 1, by omega, ?_⟩
    rw [← sys.controllableAt_def]
    exact himg_atc (Set.image_mono interior_subset hz)
  exact ⟨R_c w₀, interior_maximal hsub_atc hopen_atc ⟨w₀, hw₀, rfl⟩⟩

/-- General Baire-category characterization of openness complementing `Proposition opennessofR`
(`main.tex:956-957`): `ℛ(1)` and `𝒞(1)` are open if and only if the system is accessible and each
interior meets the dual set from `1`. -/
theorem LinearControlSystem.isOpen_reachable_and_controllable_iff
    (sys : LinearControlSystem I G U) :
    (IsOpen (sys.reachable 1) ∧ IsOpen (sys.controllable 1)) ↔
      sys.IsAccessible ∧
        (interior (sys.reachable 1) ∩ sys.controllable 1).Nonempty ∧
        (interior (sys.controllable 1) ∩ sys.reachable 1).Nonempty := by
  refine ⟨fun ⟨hR, hC⟩ ↦ ?_, fun ⟨_, ⟨g₁, hg₁_int, hg₁_ctrl⟩, ⟨g₂, hg₂_int, hg₂_reach⟩⟩ ↦ ?_⟩
  · refine ⟨sys.isOpen_reachable_and_controllable_imp_isAccessible hR hC, ?_, ?_⟩
    · refine ⟨1, ?_, sys.one_mem_controllable⟩
      rw [hR.interior_eq]; exact sys.one_mem_reachable
    · refine ⟨1, ?_, sys.one_mem_reachable⟩
      rw [hC.interior_eq]; exact sys.one_mem_controllable
  · refine ⟨?_, ?_⟩
    · rw [← sys.one_mem_interior_reachable_iff_isOpen]
      rw [sys.controllable_def, DiscreteControlSystem.mem_controllable_iff] at hg₁_ctrl
      obtain ⟨k, _, hgk⟩ := hg₁_ctrl
      rw [DiscreteControlSystem.mem_controllableAt_iff] at hgk
      obtain ⟨u, hu⟩ := hgk
      have hopen : IsOpen ((sys.homeomorphTraj k u) '' interior (sys.reachable 1)) :=
        (sys.homeomorphTraj k u).isOpenMap _ isOpen_interior
      have hsub : (sys.homeomorphTraj k u) '' interior (sys.reachable 1) ⊆ sys.reachable 1 := by
        rintro _ ⟨x, hx, rfl⟩
        rw [sys.homeomorphTraj_apply]
        exact sys.traj_image_reachable_subset k 1 u ⟨x, interior_subset hx, rfl⟩
      refine interior_maximal hsub hopen ⟨g₁, hg₁_int, ?_⟩
      rw [sys.homeomorphTraj_apply, sys.traj_def]; exact hu
    · rw [← sys.one_mem_interior_controllable_iff_isOpen, ← sys.reverse_reachable_one]
      rw [← sys.reverse_controllable_one, sys.reverse.controllable_def,
        DiscreteControlSystem.mem_controllable_iff] at hg₂_reach
      obtain ⟨k, _, hgk⟩ := hg₂_reach
      rw [DiscreteControlSystem.mem_controllableAt_iff] at hgk
      obtain ⟨u, hu⟩ := hgk
      have hopen : IsOpen ((sys.reverse.homeomorphTraj k u) ''
          interior (sys.reverse.reachable 1)) :=
        (sys.reverse.homeomorphTraj k u).isOpenMap _ isOpen_interior
      have hsub : (sys.reverse.homeomorphTraj k u) '' interior (sys.reverse.reachable 1) ⊆
          sys.reverse.reachable 1 := by
        rintro _ ⟨x, hx, rfl⟩
        rw [sys.reverse.homeomorphTraj_apply]
        exact sys.reverse.traj_image_reachable_subset k 1 u ⟨x, interior_subset hx, rfl⟩
      refine interior_maximal hsub hopen ⟨g₂, ?_, ?_⟩
      · rwa [sys.reverse_reachable_one]
      · rw [sys.reverse.homeomorphTraj_apply, sys.reverse.traj_def]; exact hu

end ReachabilityResults

end Papers.arxiv_2302_00145
