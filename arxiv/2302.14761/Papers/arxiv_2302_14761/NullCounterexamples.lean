module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Zhang, "On the convergence of
   certain indefinite theta series", arXiv:2302.14761, https://arxiv.org/abs/2302.14761v1, DOI:
   https://doi.org/10.4064/aa230418-10-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14761.Convergence

/-!
# Null-Vector Counterexamples to Un-Repaired `(n, 2)` Theta Convergence

Two explicit counterexamples showing that when null vectors `(C_j, C_j) = 0` are permitted in
`\mathcal{C}`, termwise absolute convergence in `\label{main theorem}`(1) fails in indefinite
signature `(n, 2)` (`n \ge 1`) for *On the convergence of certain indefinite theta series* by
Xiaoyu Zhang (`arXiv:2302.14761v1`, `main.tex`, lines 199, 536–540).

## Main declarations

- Signature `(2, 2)` unimodular counterexample (`Fin 4 → ℝ`): `hyperbolicPairForm`,
  `isSymm_hyperbolicPairForm`, `nondegenerate_hyperbolicPairForm`, `sigPos_hyperbolicPairForm`,
  `sigNeg_hyperbolicPairForm`, `hyperbolicPairLattice`, `dualSubmodule_hyperbolicPairLattice_eq`,
  `exists_even_hyperbolicPairLattice`, `hyperbolicPairTuple`, `hyperbolicPairNegVec`,
  `hyperbolicPairTuple_properties`, `hyperbolicPairRayVec`,
  `not_summable_norm_indefThetaTerm_hyperbolicPairForm`,
  `not_summable_indefThetaTerm_hyperbolicPairForm`,
  `exists_even_integral_lattice_not_summable_indefThetaTerm`.
- Signature `(1, 2)` regular-locus Pell counterexample (`Fin 3 → ℝ`): `lorentzOneTwoTuple`,
  `lorentzOneTwoNegVec`, `lorentzOneTwoTuple_properties`, `pellPair`, `lorentzPellVec`,
  `lorentzPellVec_mem_regSet`, `not_summable_norm_indefThetaTerm_lorentzOneTwoEvenLattice`,
  `not_summable_indefThetaTerm_lorentzOneTwoEvenLattice`,
  `exists_regSet_even_lattice_not_summable_indefThetaTerm`.

## Source correspondence

- `main.tex` §1–§2: `\label{main theorem}`(1) and Case (3) of its
  proof when `(C_j, C_j) = 0` (lines 198–199, 536–540).

## Formalization Notes

- **Failure of un-repaired `\label{main theorem}`(1) when `(C_j, C_j) = 0` is allowed (lines 199,
  536–540)**: Line 538 writes `\mathrm{sgn}(x, C_{j-1}) + \mathrm{sgn}(x, C_{j+1}) = 0 + 0 = 0`
  when `(C_j, C_j) = 0` and a boundary ray `x_0 \in \overline{U} \cap \overline{V}_{<0}` is
  parallel to `C_j`, conflating `x \in U` with `x_0`:
  1. `exists_even_integral_lattice_not_summable_indefThetaTerm` constructs an even unimodular
     lattice `\mathbb{Z}^4` in signature `(2, 2)` and pairwise non-parallel primitive lattice
     vectors `C : ZMod 4 → Fin 4 → ℝ` satisfying `(I.1)`–`(I.3)` and `NoThreeConsecutiveNull` for
     which `indefThetaTerm` has constant nonzero value along `g_k = (k + 1, 1, 0, 1) \in L`.
  2. `exists_regSet_even_lattice_not_summable_indefThetaTerm` constructs an even integral lattice
     `(2\mathbb{Z})^3` in signature `(1, 2)` and pairwise non-parallel vectors
     `C : ZMod 4 → Fin 3 → ℝ` satisfying `(I.1)`–`(I.3)` and `NoThreeConsecutiveNull` for which
     `indefThetaTerm` has constant nonzero value along a Pell family `x_m \in L \cap
     \mathrm{Reg}(\mathcal{C})` lying strictly inside the open regular locus.
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

/-! ### 1. Counterexample 1: signature `(2, 2)` even unimodular lattice `ℤ^4` with null `C_0` -/

section CounterexampleHyperbolicPair

private theorem forall_zmod_four {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (j : ZMod 4) : P j := by
  fin_cases j; exacts [h0, h1, h2, h3]

private theorem univ_zmod_four : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide

private theorem sum_zmod_four (f : ZMod 4 → ℝ) :
    (∑ j : ZMod 4, f j) = f 0 + f 1 + f 2 + f 3 := by
  rw [univ_zmod_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private theorem zmod_four_step :
    (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 ∧
      (0 : ZMod 4) - 1 = 3 ∧ (1 : ZMod 4) - 1 = 0 ∧ (2 : ZMod 4) - 1 = 1 ∧
      (3 : ZMod 4) - 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem not_summable_of_const_subseq {α E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : α → E} {g : ℕ → α} (hg : Function.Injective g) {z : E} (hz : z ≠ 0)
    (hfg : ∀ k : ℕ, f (g k) = z) : ¬ Summable f := by
  intro hf
  have htend0 := (hf.comp_injective hg).tendsto_atTop_zero
  have hcomp : f ∘ g = fun _ : ℕ ↦ z := funext hfg
  rw [hcomp] at htend0
  exact hz (tendsto_nhds_unique tendsto_const_nhds htend0)

/-- Split-hyperbolic symmetric bilinear form `u_0 v_2 + u_2 v_0 + u_1 v_3 + u_3 v_1` of signature
`(2, 2)` on `Fin 4 → ℝ`. -/
def hyperbolicPairForm : BilinForm ℝ (Fin 4 → ℝ) :=
  ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 2) +
      (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 0)) +
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 3) +
      (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 3) (LinearMap.proj 1))

theorem hyperbolicPairForm_def :
    hyperbolicPairForm =
      ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 2) +
          (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 0)) +
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 3) +
          (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 3) (LinearMap.proj 1)) := by rfl

@[simp, grind =]
theorem hyperbolicPairForm_apply (u v : Fin 4 → ℝ) :
    hyperbolicPairForm u v = u 0 * v 2 + u 2 * v 0 + u 1 * v 3 + u 3 * v 1 := by
  simp only [hyperbolicPairForm_def, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.proj_apply]; ring

/-- `hyperbolicPairForm` is symmetric. -/
theorem isSymm_hyperbolicPairForm : hyperbolicPairForm.IsSymm :=
  ⟨fun u v ↦ by simp only [hyperbolicPairForm_apply]; ring⟩

/-- `hyperbolicPairForm` is non-degenerate. -/
theorem nondegenerate_hyperbolicPairForm : hyperbolicPairForm.Nondegenerate := by
  have hleft : ∀ u : Fin 4 → ℝ, (∀ v, hyperbolicPairForm u v = 0) → u = 0 := fun u hu ↦ by
    have h0 := hu ![0, 0, 1, 0]; have h1 := hu ![0, 0, 0, 1]
    have h2 := hu ![1, 0, 0, 0]; have h3 := hu ![0, 1, 0, 0]
    simp only [hyperbolicPairForm_apply, Matrix.cons_val] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp <;> linarith
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (isSymm_hyperbolicPairForm.eq v u).trans (hv u)⟩

private theorem sigPos_and_sigNeg_hyperbolicPairForm :
    sigPos hyperbolicPairForm.toQuadraticMap = 2 ∧
      sigNeg hyperbolicPairForm.toQuadraticMap = 2 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hQnd : hyperbolicPairForm.toQuadraticMap.Nondegenerate :=
    nondegenerate_hyperbolicPairForm.toQuadraticMap
      (LinearMap.ext₂ fun x y ↦ isSymm_hyperbolicPairForm.eq y x)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate hyperbolicPairForm.toQuadraticMap
    hQnd
  rw [Module.finrank_fin_fun] at hsum
  let fp : Fin 2 → Fin 4 → ℝ := ![![1, 0, 1, 0], ![0, 1, 0, 1]]
  have hfp_ortho : hyperbolicPairForm.iIsOrtho fp :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [fp]
  have hle_pos := hyperbolicPairForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho hfp_ortho
    fun i ↦ by fin_cases i <;> simp [fp]
  let fn : Fin 2 → Fin 4 → ℝ := ![![1, 0, -1, 0], ![0, 1, 0, -1]]
  have hfn_ortho : hyperbolicPairForm.iIsOrtho fn :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | simp [fn]
  have hle_neg := hyperbolicPairForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hfn_ortho
    fun i ↦ by fin_cases i <;> simp [fn]
  rw [Fintype.card_fin] at hle_pos hle_neg; omega

/-- The positive index of inertia of `hyperbolicPairForm` is `2`. -/
@[simp]
theorem sigPos_hyperbolicPairForm : sigPos hyperbolicPairForm.toQuadraticMap = 2 :=
  sigPos_and_sigNeg_hyperbolicPairForm.1

/-- The negative index of inertia of `hyperbolicPairForm` is `2`. -/
@[simp]
theorem sigNeg_hyperbolicPairForm : sigNeg hyperbolicPairForm.toQuadraticMap = 2 :=
  sigPos_and_sigNeg_hyperbolicPairForm.2

/-- Standard integer coordinate lattice `ℤ^4 ≤ (Fin 4 → ℝ)`. -/
noncomputable def hyperbolicPairLattice : Submodule ℤ (Fin 4 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

theorem hyperbolicPairLattice_def :
    hyperbolicPairLattice = Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))) := by rfl

@[simp, grind =]
theorem mem_hyperbolicPairLattice_iff {x : Fin 4 → ℝ} :
    x ∈ hyperbolicPairLattice ↔ ∀ i : Fin 4, ∃ m : ℤ, x i = m := by
  rw [hyperbolicPairLattice_def, (Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, eq_intCast, eq_comm]

/-- `hyperbolicPairLattice` carries the discrete topology. -/
instance instDiscreteTopologyHyperbolicPairLattice : DiscreteTopology hyperbolicPairLattice := by
  rw [hyperbolicPairLattice_def]; infer_instance

/-- `hyperbolicPairLattice` is a full `ℤ`-lattice in `Fin 4 → ℝ`. -/
instance instIsZLatticeHyperbolicPairLattice : IsZLattice ℝ hyperbolicPairLattice where
  span_top := by rw [hyperbolicPairLattice_def]; exact IsZLattice.span_top

/-- `hyperbolicPairLattice` is unimodular (self-dual) with respect to `hyperbolicPairForm`. -/
@[simp]
theorem dualSubmodule_hyperbolicPairLattice_eq :
    hyperbolicPairForm.dualSubmodule hyperbolicPairLattice = hyperbolicPairLattice := by
  ext x; rw [LinearMap.BilinForm.mem_dualSubmodule, mem_hyperbolicPairLattice_iff]; constructor
  · intro hx i
    have he (k : Fin 4) : Pi.basisFun ℝ (Fin 4) k ∈ hyperbolicPairLattice := by
      rw [hyperbolicPairLattice_def]; exact Submodule.subset_span ⟨k, rfl⟩
    fin_cases i
    · obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ (he 2))
      exact ⟨m, by simpa [Pi.basisFun_apply, Pi.single_apply] using hm.symm⟩
    · obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ (he 3))
      exact ⟨m, by simpa [Pi.basisFun_apply, Pi.single_apply] using hm.symm⟩
    · obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ (he 0))
      exact ⟨m, by simpa [Pi.basisFun_apply, Pi.single_apply] using hm.symm⟩
    · obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ (he 1))
      exact ⟨m, by simpa [Pi.basisFun_apply, Pi.single_apply] using hm.symm⟩
  · intro hx y hy
    rw [mem_hyperbolicPairLattice_iff] at hy
    obtain ⟨m0, hm0⟩ := hx 0; obtain ⟨m1, hm1⟩ := hx 1
    obtain ⟨m2, hm2⟩ := hx 2; obtain ⟨m3, hm3⟩ := hx 3
    obtain ⟨n0, hn0⟩ := hy 0; obtain ⟨n1, hn1⟩ := hy 1
    obtain ⟨n2, hn2⟩ := hy 2; obtain ⟨n3, hn3⟩ := hy 3
    refine Submodule.mem_one.mpr ⟨m0 * n2 + m2 * n0 + m1 * n3 + m3 * n1, ?_⟩
    simp only [hyperbolicPairForm_apply, hm0, hm1, hm2, hm3, hn0, hn1, hn2, hn3,
      algebraMap_int_eq, eq_intCast]; push_cast; ring

/-- Every vector in `hyperbolicPairLattice` has even integer self-pairing under
`hyperbolicPairForm`. -/
theorem exists_even_hyperbolicPairLattice {x : Fin 4 → ℝ} (hx : x ∈ hyperbolicPairLattice) :
    ∃ m : ℤ, hyperbolicPairForm x x = 2 * m := by
  rw [mem_hyperbolicPairLattice_iff] at hx
  obtain ⟨m0, hm0⟩ := hx 0; obtain ⟨m1, hm1⟩ := hx 1
  obtain ⟨m2, hm2⟩ := hx 2; obtain ⟨m3, hm3⟩ := hx 3
  refine ⟨m0 * m2 + m1 * m3, ?_⟩
  simp only [hyperbolicPairForm_apply, hm0, hm1, hm2, hm3]; push_cast; ring

/-- Cyclic 4-tuple in `hyperbolicPairLattice` with null vector `![1, 0, 0, 0]` at index `0`. -/
def hyperbolicPairTuple (j : ZMod 4) : Fin 4 → ℝ :=
  if j = 0 then ![1, 0, 0, 0] else if j = 1 then ![0, 2, 0, -1]
  else if j = 2 then ![-1, 0, 1, 0] else ![0, -1, 0, 2]

theorem hyperbolicPairTuple_def (j : ZMod 4) :
    hyperbolicPairTuple j = if j = 0 then ![1, 0, 0, 0] else if j = 1 then ![0, 2, 0, -1]
      else if j = 2 then ![-1, 0, 1, 0] else ![0, -1, 0, 2] := by rfl

@[simp] theorem hyperbolicPairTuple_zero : hyperbolicPairTuple 0 = ![1, 0, 0, 0] := by rfl
@[simp] theorem hyperbolicPairTuple_one : hyperbolicPairTuple 1 = ![0, 2, 0, -1] := by
  rw [hyperbolicPairTuple_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem hyperbolicPairTuple_two : hyperbolicPairTuple 2 = ![-1, 0, 1, 0] := by
  rw [hyperbolicPairTuple_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem hyperbolicPairTuple_three : hyperbolicPairTuple 3 = ![0, -1, 0, 2] := by
  rw [hyperbolicPairTuple_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]

/-- Negative basepoint `![1, 1, -1, -1]` for `hyperbolicPairForm`. -/
def hyperbolicPairNegVec : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem hyperbolicPairNegVec_def : hyperbolicPairNegVec = ![1, 1, -1, -1] := by rfl

/-- `hyperbolicPairTuple` consists of pairwise non-parallel nonzero vectors in
`hyperbolicPairLattice` satisfying `NoThreeConsecutiveNull`, `IncidenceOne`, `IncidenceTwo`, and
`IncidenceThree`, and `hyperbolicPairNegVec` lies in `negCone hyperbolicPairForm`. -/
theorem hyperbolicPairTuple_properties :
    (∀ j : ZMod 4, hyperbolicPairTuple j ≠ 0) ∧
      Function.Injective hyperbolicPairTuple ∧
      PairwiseNonParallel hyperbolicPairTuple ∧
      (∀ j : ZMod 4, hyperbolicPairTuple j ∈ hyperbolicPairLattice) ∧
      NoThreeConsecutiveNull hyperbolicPairForm hyperbolicPairTuple ∧
      IncidenceOne hyperbolicPairForm hyperbolicPairTuple ∧
      IncidenceTwo hyperbolicPairForm hyperbolicPairTuple ∧
      IncidenceThree hyperbolicPairForm hyperbolicPairTuple ∧
      hyperbolicPairNegVec ∈ negCone hyperbolicPairForm := by
  obtain ⟨hz01, hz11, hz21, hz31, hz0m, hz1m, hz2m, hz3m⟩ := zmod_four_step
  have hne : ∀ j : ZMod 4, hyperbolicPairTuple j ≠ 0 := by
    refine forall_zmod_four ?_ ?_ ?_ ?_
    · intro h; have h0 := congrFun h 0; norm_num at h0
    · intro h; have h1 := congrFun h 1; norm_num at h1
    · intro h; have h0 := congrFun h 0; norm_num at h0
    · intro h; have h1 := congrFun h 1; norm_num at h1
  have hpnp : PairwiseNonParallel hyperbolicPairTuple := by
    rw [pairwiseNonParallel_def]
    refine forall_zmod_four ?_ ?_ ?_ ?_ <;> refine forall_zmod_four ?_ ?_ ?_ ?_
    all_goals intro hij; try exact (hij rfl).elim
    all_goals
      rintro ⟨c, hc⟩
      have h0 := congrFun hc 0; have h1 := congrFun hc 1
      have h2 := congrFun hc 2; have h3 := congrFun hc 3
      simp only [hyperbolicPairTuple_zero, hyperbolicPairTuple_one, hyperbolicPairTuple_two,
        hyperbolicPairTuple_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h0 h1 h2 h3
      linarith
  have hinj : Function.Injective hyperbolicPairTuple := fun i j hij ↦
    by_contra fun hne_ij ↦ ((pairwiseNonParallel_def _).mp hpnp) i j hne_ij ⟨1, by simpa using hij⟩
  have hmem : ∀ j : ZMod 4, hyperbolicPairTuple j ∈ hyperbolicPairLattice := by
    refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [mem_hyperbolicPairLattice_iff]; intro i; fin_cases i
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
    · rw [mem_hyperbolicPairLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨0, by simp⟩, ⟨-1, by simp⟩]
    · rw [mem_hyperbolicPairLattice_iff]; intro i; fin_cases i
      exacts [⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
    · rw [mem_hyperbolicPairLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨2, by simp⟩]
  refine ⟨hne, hinj, hpnp, hmem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [noThreeConsecutiveNull_def]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [hz0m, hz01]; norm_num
    · rw [hz1m, hz11]; norm_num
    · rw [hz2m, hz21]; norm_num
    · rw [hz3m, hz31]; norm_num
  · rw [incidenceOne_iff]; refine forall_zmod_four ?_ ?_ ?_ ?_ <;> norm_num
  · rw [incidenceTwo_def]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [hz01]; norm_num
    · rw [hz11]; norm_num
    · rw [hz21]; norm_num
    · rw [hz31]; norm_num
  · rw [incidenceThree_def]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [hz0m, hz01]; norm_num
    · rw [hz1m, hz11]; norm_num
    · rw [hz2m, hz21]; norm_num
    · rw [hz3m, hz31]; norm_num
  · rw [mem_negCone_iff, hyperbolicPairNegVec_def]; norm_num

/-- Lattice ray `g k = ![k + 1, 1, 0, 1]` in `hyperbolicPairLattice` along which
`hyperbolicPairForm (g k) (g k) = 2` and `windingSum = 2`. -/
def hyperbolicPairRayVec (k : ℕ) : Fin 4 → ℝ := ![(k : ℝ) + 1, 1, 0, 1]

theorem hyperbolicPairRayVec_def (k : ℕ) :
    hyperbolicPairRayVec k = ![(k : ℝ) + 1, 1, 0, 1] := by rfl

private theorem hyperbolicPairRayVec_mem_lattice (k : ℕ) :
    hyperbolicPairRayVec k ∈ hyperbolicPairLattice := by
  rw [mem_hyperbolicPairLattice_iff]; intro i; fin_cases i <;> simp only [hyperbolicPairRayVec_def]
  exacts [⟨(k : ℤ) + 1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]

private theorem indefThetaTerm_hyperbolicPairRayVec (k : ℕ) (τ : UpperHalfPlane) :
    indefThetaTerm hyperbolicPairForm hyperbolicPairTuple hyperbolicPairNegVec
      (0 + hyperbolicPairRayVec k) τ =
      (2 : ℂ) * Complex.exp (Real.pi * Complex.I * (2 : ℂ) * (τ : ℂ)) := by
  obtain ⟨hz01, hz11, hz21, hz31, -, -, -, -⟩ := zmod_four_step
  rw [zero_add, indefThetaTerm_def, indefThetaKernel_def]
  have hself : hyperbolicPairForm (hyperbolicPairRayVec k) (hyperbolicPairRayVec k) = 2 := by
    simp [hyperbolicPairRayVec_def]; ring
  have hwv : windingSum hyperbolicPairForm hyperbolicPairTuple hyperbolicPairNegVec = 0 := by
    rw [windingSum_def, sum_zmod_four, hz01, hz11, hz21, hz31]
    have hv0 : hyperbolicPairForm hyperbolicPairNegVec (hyperbolicPairTuple 0) = -1 := by
      simp [hyperbolicPairNegVec_def]
    have hv1 : hyperbolicPairForm hyperbolicPairNegVec (hyperbolicPairTuple 1) = -3 := by
      simp [hyperbolicPairNegVec_def]; norm_num
    have hv2 : hyperbolicPairForm hyperbolicPairNegVec (hyperbolicPairTuple 2) = 2 := by
      simp [hyperbolicPairNegVec_def]; norm_num
    have hv3 : hyperbolicPairForm hyperbolicPairNegVec (hyperbolicPairTuple 3) = 3 := by
      simp [hyperbolicPairNegVec_def]; norm_num
    rw [hv0, hv1, hv2, hv3, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
      Real.sign_of_neg (by norm_num : (-3 : ℝ) < 0), Real.sign_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hwk : windingSum hyperbolicPairForm hyperbolicPairTuple (hyperbolicPairRayVec k) = 2 := by
    rw [windingSum_def, sum_zmod_four, hz01, hz11, hz21, hz31]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb0 : hyperbolicPairForm (hyperbolicPairRayVec k) (hyperbolicPairTuple 0) = 0 := by
      simp [hyperbolicPairRayVec_def]
    have hb1 : hyperbolicPairForm (hyperbolicPairRayVec k) (hyperbolicPairTuple 1) = 1 := by
      simp [hyperbolicPairRayVec_def]; norm_num
    have hb2 : hyperbolicPairForm (hyperbolicPairRayVec k) (hyperbolicPairTuple 2) = (k : ℝ) + 1 :=
      by simp [hyperbolicPairRayVec_def]
    have hb3 : hyperbolicPairForm (hyperbolicPairRayVec k) (hyperbolicPairTuple 3) = 1 := by
      simp [hyperbolicPairRayVec_def]; norm_num
    rw [hb0, hb1, hb2, hb3, Real.sign_zero, Real.sign_of_pos zero_lt_one, Real.sign_of_pos hk_pos]
    norm_num
  rw [hself, hwv, hwk]; norm_num

/-- For every `τ : UpperHalfPlane`, the `(2, 2)` indefinite theta summands of `hyperbolicPairForm`
with respect to `hyperbolicPairTuple` and `hyperbolicPairNegVec` fail to be summable over
`hyperbolicPairLattice`. -/
theorem not_summable_indefThetaTerm_hyperbolicPairForm (τ : UpperHalfPlane) :
    ¬ Summable fun l : hyperbolicPairLattice ↦
      indefThetaTerm hyperbolicPairForm hyperbolicPairTuple hyperbolicPairNegVec
        (0 + (l : Fin 4 → ℝ)) τ := by
  let g : ℕ → hyperbolicPairLattice :=
    fun k ↦ ⟨hyperbolicPairRayVec k, hyperbolicPairRayVec_mem_lattice k⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    simpa [g, hyperbolicPairRayVec_def] using congrFun (congrArg Subtype.val h) 0
  exact not_summable_of_const_subseq hg_inj (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    fun k ↦ indefThetaTerm_hyperbolicPairRayVec k τ

/-- For every `τ : UpperHalfPlane`, the norms of the `(2, 2)` indefinite theta summands of
`hyperbolicPairForm` fail to be summable over `hyperbolicPairLattice`. -/
theorem not_summable_norm_indefThetaTerm_hyperbolicPairForm (τ : UpperHalfPlane) :
    ¬ Summable fun l : hyperbolicPairLattice ↦
      ‖indefThetaTerm hyperbolicPairForm hyperbolicPairTuple hyperbolicPairNegVec
        (0 + (l : Fin 4 → ℝ)) τ‖ :=
  fun h ↦ not_summable_indefThetaTerm_hyperbolicPairForm τ h.of_norm

/-- In signature `(2, 2)` on `Fin 4 → ℝ`, there exist a symmetric non-degenerate bilinear form `B`,
an even unimodular full `ℤ`-lattice `L`, `μ ∈ B.dualSubmodule L`, an injective pairwise
non-parallel tuple `C : ZMod 4 → Fin 4 → ℝ` of nonzero vectors in `L` satisfying
`NoThreeConsecutiveNull` and `IncidenceOne`–`IncidenceThree`, and `v ∈ negCone B` such that neither
`indefThetaTerm B C v (μ + l) τ` nor its norm is summable over `l : L`. -/
theorem exists_even_integral_lattice_not_summable_indefThetaTerm :
    ∃ (B : BilinForm ℝ (Fin 4 → ℝ)) (L : Submodule ℤ (Fin 4 → ℝ))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (C : ZMod 4 → Fin 4 → ℝ) (v μ : Fin 4 → ℝ),
      B.IsSymm ∧ B.Nondegenerate ∧
      sigPos B.toQuadraticMap = 2 ∧ sigNeg B.toQuadraticMap = 2 ∧
      B.dualSubmodule L = L ∧ (∀ x ∈ L, ∃ m : ℤ, B x x = 2 * m) ∧
      μ ∈ B.dualSubmodule L ∧
      (∀ j : ZMod 4, C j ≠ 0) ∧ Function.Injective C ∧ PairwiseNonParallel C ∧
      (∀ j : ZMod 4, C j ∈ L) ∧ NoThreeConsecutiveNull B C ∧
      IncidenceOne B C ∧ IncidenceTwo B C ∧ IncidenceThree B C ∧
      v ∈ negCone B ∧
      ∀ τ : UpperHalfPlane,
        ¬ Summable (fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : Fin 4 → ℝ)) τ‖) ∧
          ¬ Summable (fun l : L ↦ indefThetaTerm B C v (μ + (l : Fin 4 → ℝ)) τ) := by
  obtain ⟨hne, hinj, hpnp, hmem, hno3, hI1, hI2, hI3, hv⟩ := hyperbolicPairTuple_properties
  exact ⟨hyperbolicPairForm, hyperbolicPairLattice, inferInstance, inferInstance,
    hyperbolicPairTuple, hyperbolicPairNegVec, 0, isSymm_hyperbolicPairForm,
    nondegenerate_hyperbolicPairForm, sigPos_hyperbolicPairForm, sigNeg_hyperbolicPairForm,
    dualSubmodule_hyperbolicPairLattice_eq, fun x hx ↦ exists_even_hyperbolicPairLattice hx,
    Submodule.zero_mem _, hne, hinj, hpnp, hmem, hno3, hI1, hI2, hI3, hv, fun τ ↦
      ⟨not_summable_norm_indefThetaTerm_hyperbolicPairForm τ,
        not_summable_indefThetaTerm_hyperbolicPairForm τ⟩⟩

end CounterexampleHyperbolicPair

/-! ### 2. Counterexample 2: signature `(1, 2)` even lattice `(2ℤ)^3` with regular Pell orbit -/

section CounterexampleLorentzPell

/-- Cyclic 4-tuple in `Fin 3 → ℝ` with null vector `![√2, 1, 1]` at index `0`. -/
noncomputable def lorentzOneTwoTuple (j : ZMod 4) : Fin 3 → ℝ :=
  if j = 0 then ![√2, 1, 1] else if j = 1 then ![√2, 2, 0]
  else if j = 2 then ![-2 * √2, -4, -2] else ![√2, 0, 2]

theorem lorentzOneTwoTuple_def (j : ZMod 4) :
    lorentzOneTwoTuple j = if j = 0 then ![√2, 1, 1] else if j = 1 then ![√2, 2, 0]
      else if j = 2 then ![-2 * √2, -4, -2] else ![√2, 0, 2] := by rfl

@[simp] theorem lorentzOneTwoTuple_zero : lorentzOneTwoTuple 0 = ![√2, 1, 1] := by rfl
@[simp] theorem lorentzOneTwoTuple_one : lorentzOneTwoTuple 1 = ![√2, 2, 0] := by
  rw [lorentzOneTwoTuple_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem lorentzOneTwoTuple_two : lorentzOneTwoTuple 2 = ![-2 * √2, -4, -2] := by
  rw [lorentzOneTwoTuple_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem lorentzOneTwoTuple_three : lorentzOneTwoTuple 3 = ![√2, 0, 2] := by
  rw [lorentzOneTwoTuple_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]

/-- Negative basepoint `![0, 1, 0]` for `lorentzOneTwoForm`. -/
def lorentzOneTwoNegVec : Fin 3 → ℝ := ![0, 1, 0]

theorem lorentzOneTwoNegVec_def : lorentzOneTwoNegVec = ![0, 1, 0] := by rfl

private theorem sq_sqrt_two_eq : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt_two_mul_self_eq : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)

/-- `lorentzOneTwoTuple` consists of pairwise non-parallel nonzero vectors satisfying
`NoThreeConsecutiveNull`, `IncidenceOne`, `IncidenceTwo`, and `IncidenceThree` with respect to
`lorentzOneTwoForm`, and `lorentzOneTwoNegVec` lies in `negCone lorentzOneTwoForm`. -/
theorem lorentzOneTwoTuple_properties :
    (∀ j : ZMod 4, lorentzOneTwoTuple j ≠ 0) ∧
      Function.Injective lorentzOneTwoTuple ∧
      PairwiseNonParallel lorentzOneTwoTuple ∧
      NoThreeConsecutiveNull lorentzOneTwoForm lorentzOneTwoTuple ∧
      IncidenceOne lorentzOneTwoForm lorentzOneTwoTuple ∧
      IncidenceTwo lorentzOneTwoForm lorentzOneTwoTuple ∧
      IncidenceThree lorentzOneTwoForm lorentzOneTwoTuple ∧
      lorentzOneTwoNegVec ∈ negCone lorentzOneTwoForm := by
  obtain ⟨hz01, hz11, hz21, hz31, hz0m, hz1m, hz2m, hz3m⟩ := zmod_four_step
  have hne : ∀ j : ZMod 4, lorentzOneTwoTuple j ≠ 0 := by
    refine forall_zmod_four ?_ ?_ ?_ ?_
    · intro h; have h1 := congrFun h 1; norm_num at h1
    · intro h; have h1 := congrFun h 1; norm_num at h1
    · intro h; have h1 := congrFun h 1; norm_num at h1
    · intro h; have h2 := congrFun h 2; norm_num at h2
  have hpnp : PairwiseNonParallel lorentzOneTwoTuple := by
    rw [pairwiseNonParallel_def]
    refine forall_zmod_four ?_ ?_ ?_ ?_ <;> refine forall_zmod_four ?_ ?_ ?_ ?_
    all_goals intro hij; try exact (hij rfl).elim
    all_goals
      rintro ⟨c, hc⟩
      have h1 := congrFun hc 1; have h2 := congrFun hc 2
      simp only [lorentzOneTwoTuple_zero, lorentzOneTwoTuple_one, lorentzOneTwoTuple_two,
        lorentzOneTwoTuple_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h1 h2
      linarith
  have hinj : Function.Injective lorentzOneTwoTuple := fun i j hij ↦
    by_contra fun hne_ij ↦ ((pairwiseNonParallel_def _).mp hpnp) i j hne_ij ⟨1, by simpa using hij⟩
  have h00 : lorentzOneTwoForm (lorentzOneTwoTuple 0) (lorentzOneTwoTuple 0) = 0 := by simp; ring
  have h11 : lorentzOneTwoForm (lorentzOneTwoTuple 1) (lorentzOneTwoTuple 1) = -2 := by simp; ring
  have h22 : lorentzOneTwoForm (lorentzOneTwoTuple 2) (lorentzOneTwoTuple 2) = -12 := by
    simp only [lorentzOneTwoForm_apply, lorentzOneTwoTuple_two, Matrix.cons_val]
    nlinarith [sq_sqrt_two_eq]
  have h33 : lorentzOneTwoForm (lorentzOneTwoTuple 3) (lorentzOneTwoTuple 3) = -2 := by simp; ring
  have h01 : lorentzOneTwoForm (lorentzOneTwoTuple 0) (lorentzOneTwoTuple 1) = 0 := by simp
  have h12 : lorentzOneTwoForm (lorentzOneTwoTuple 1) (lorentzOneTwoTuple 2) = 4 := by
    simp only [lorentzOneTwoForm_apply, lorentzOneTwoTuple_one, lorentzOneTwoTuple_two,
      Matrix.cons_val]; nlinarith [sqrt_two_mul_self_eq]
  have h23 : lorentzOneTwoForm (lorentzOneTwoTuple 2) (lorentzOneTwoTuple 3) = 0 := by
    simp only [lorentzOneTwoForm_apply, lorentzOneTwoTuple_two, lorentzOneTwoTuple_three,
      Matrix.cons_val]; nlinarith [sqrt_two_mul_self_eq]
  have h30 : lorentzOneTwoForm (lorentzOneTwoTuple 3) (lorentzOneTwoTuple 0) = 0 := by simp
  have h02 : lorentzOneTwoForm (lorentzOneTwoTuple 0) (lorentzOneTwoTuple 2) = 2 := by
    simp only [lorentzOneTwoForm_apply, lorentzOneTwoTuple_zero, lorentzOneTwoTuple_two,
      Matrix.cons_val]; nlinarith [sqrt_two_mul_self_eq]
  have h31 : lorentzOneTwoForm (lorentzOneTwoTuple 3) (lorentzOneTwoTuple 1) = 2 := by simp
  have h20 := (isSymm_lorentzOneTwoForm.eq _ _).trans h02
  have h13 := (isSymm_lorentzOneTwoForm.eq _ _).trans h31
  have h10 := (isSymm_lorentzOneTwoForm.eq _ _).trans h01
  have h21 := (isSymm_lorentzOneTwoForm.eq _ _).trans h12
  have h32 := (isSymm_lorentzOneTwoForm.eq _ _).trans h23
  refine ⟨hne, hinj, hpnp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [noThreeConsecutiveNull_def]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [hz0m, hz01, h33, h00, h11]; norm_num
    · rw [hz1m, hz11, h00, h11, h22]; norm_num
    · rw [hz2m, hz21, h11, h22, h33]; norm_num
    · rw [hz3m, hz31, h22, h33, h00]; norm_num
  · rw [incidenceOne_iff]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [h00]
    · rw [h11]; norm_num
    · rw [h22]; norm_num
    · rw [h33]; norm_num
  · rw [incidenceTwo_def]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [hz01, h00, h11, h01]; norm_num
    · rw [hz11, h11, h22, h12]; norm_num
    · rw [hz21, h22, h33, h23]; norm_num
    · rw [hz31, h33, h00, h30]; norm_num
  · rw [incidenceThree_def]; refine forall_zmod_four ?_ ?_ ?_ ?_
    · rw [hz0m, hz01, h00, h31]; norm_num
    · rw [hz1m, hz11, h11, h02, h10, h12]; norm_num
    · rw [hz2m, hz21, h22, h13, h21, h23]; norm_num
    · rw [hz3m, hz31, h33, h20, h32, h30]; norm_num
  · rw [mem_negCone_iff, lorentzOneTwoNegVec_def]; norm_num

/-- Positive integer solutions `(p_m, q_m)` to the Pell equation `p^2 - 2 q^2 = 1`, starting at
`(3, 2)` and iterating `(p, q) ↦ (3 p + 4 q, 2 p + 3 q)`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | m + 1 => (3 * (pellPair m).1 + 4 * (pellPair m).2, 2 * (pellPair m).1 + 3 * (pellPair m).2)

@[simp] theorem pellPair_zero : pellPair 0 = (3, 2) := by rfl
@[simp] theorem pellPair_succ (m : ℕ) :
    pellPair (m + 1) =
      (3 * (pellPair m).1 + 4 * (pellPair m).2, 2 * (pellPair m).1 + 3 * (pellPair m).2) := by rfl

private theorem pellPair_sq_sub_two_mul_sq (m : ℕ) :
    ((pellPair m).1 : ℝ) ^ 2 - 2 * ((pellPair m).2 : ℝ) ^ 2 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    simp only [pellPair_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination 1 * ih

private theorem pellPair_ge (m : ℕ) : 3 ≤ (pellPair m).1 ∧ 2 ≤ (pellPair m).2 := by
  induction m with
  | zero => simp
  | succ m ih => simp only [pellPair_succ]; omega

private theorem strictMono_pellPair_fst : StrictMono fun m : ℕ ↦ (pellPair m).1 :=
  strictMono_nat_of_lt_succ fun m ↦ by have := pellPair_ge m; simp only [pellPair_succ]; omega

/-- Even-lattice Pell vector `![2 * p_m, 2 * q_m, 2 * q_m] ∈ lorentzOneTwoEvenLattice`. -/
def lorentzPellVec (m : ℕ) : Fin 3 → ℝ :=
  ![2 * ((pellPair m).1 : ℝ), 2 * ((pellPair m).2 : ℝ), 2 * ((pellPair m).2 : ℝ)]

theorem lorentzPellVec_def (m : ℕ) :
    lorentzPellVec m =
      ![2 * ((pellPair m).1 : ℝ), 2 * ((pellPair m).2 : ℝ), 2 * ((pellPair m).2 : ℝ)] := by rfl

private theorem lorentzPellVec_mem_lattice (m : ℕ) :
    lorentzPellVec m ∈ lorentzOneTwoEvenLattice := by
  rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i <;> simp only [lorentzPellVec_def]
  exacts [⟨((pellPair m).1 : ℤ), by simp⟩, ⟨((pellPair m).2 : ℤ), by simp⟩,
    ⟨((pellPair m).2 : ℤ), by simp⟩]

private theorem injective_lorentzPellSubtype :
    Function.Injective (fun m : ℕ ↦
      (⟨lorentzPellVec m, lorentzPellVec_mem_lattice m⟩ : lorentzOneTwoEvenLattice)) := by
  intro m₁ m₂ h
  have h0 := congrFun (congrArg Subtype.val h) 0
  simp only [lorentzPellVec_def, Matrix.cons_val, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
    or_false, Nat.cast_inj] at h0
  exact strictMono_pellPair_fst.injective h0

private theorem lorentzOneTwoForm_lorentzPellVec_tuple_pos (m : ℕ) (j : ZMod 4) :
    0 < lorentzOneTwoForm (lorentzPellVec m) (lorentzOneTwoTuple j) := by
  let p : ℝ := (pellPair m).1
  let q : ℝ := (pellPair m).2
  have hpell : p ^ 2 - 2 * q ^ 2 = 1 := pellPair_sq_sub_two_mul_sq m
  have hp_ge : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (pellPair_ge m).1
  have hq_ge : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (pellPair_ge m).2
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsub1 : 0 < √2 * p - 2 * q := by
    have hprod : (√2 * p - 2 * q) * (√2 * p + 2 * q) = 2 := by
      calc (√2 * p - 2 * q) * (√2 * p + 2 * q) = (√2) ^ 2 * p ^ 2 - 4 * q ^ 2 := by ring
        _ = 2 * (p ^ 2 - 2 * q ^ 2) := by rw [sq_sqrt_two_eq]; ring
        _ = 2 := by rw [hpell]; norm_num
    nlinarith [mul_pos hs2_pos (by linarith : 0 < p)]
  have hsub2 : 0 < 3 * q - √2 * p := by
    have hprod : (3 * q - √2 * p) * (3 * q + √2 * p) = 5 * q ^ 2 - 2 := by
      calc (3 * q - √2 * p) * (3 * q + √2 * p) = 9 * q ^ 2 - (√2) ^ 2 * p ^ 2 := by ring
        _ = 5 * q ^ 2 - 2 * (p ^ 2 - 2 * q ^ 2) := by rw [sq_sqrt_two_eq]; ring
        _ = 5 * q ^ 2 - 2 := by rw [hpell]; ring
    nlinarith [mul_pos hs2_pos (by linarith : 0 < p)]
  revert j; refine forall_zmod_four ?_ ?_ ?_ ?_
  · simp only [lorentzOneTwoForm_apply, lorentzPellVec_def, lorentzOneTwoTuple_zero,
      Matrix.cons_val]
    change 0 < 2 * p * √2 - 2 * q * 1 - 2 * q * 1; linarith
  · simp only [lorentzOneTwoForm_apply, lorentzPellVec_def, lorentzOneTwoTuple_one,
      Matrix.cons_val]
    change 0 < 2 * p * √2 - 2 * q * 2 - 2 * q * 0; linarith
  · simp only [lorentzOneTwoForm_apply, lorentzPellVec_def, lorentzOneTwoTuple_two,
      Matrix.cons_val]
    change 0 < 2 * p * (-2 * √2) - 2 * q * -4 - 2 * q * -2; linarith
  · simp only [lorentzOneTwoForm_apply, lorentzPellVec_def, lorentzOneTwoTuple_three,
      Matrix.cons_val]
    change 0 < 2 * p * √2 - 2 * q * 0 - 2 * q * 2; linarith

/-- Every Pell vector `lorentzPellVec m` lies strictly inside the open regular locus
`regSet lorentzOneTwoForm lorentzOneTwoTuple`. -/
theorem lorentzPellVec_mem_regSet (m : ℕ) :
    lorentzPellVec m ∈ regSet lorentzOneTwoForm lorentzOneTwoTuple :=
  mem_regSet_iff.mpr fun j ↦ (lorentzOneTwoForm_lorentzPellVec_tuple_pos m j).ne'

private theorem indefThetaTerm_lorentzPellVec (m : ℕ) (τ : UpperHalfPlane) :
    indefThetaTerm lorentzOneTwoForm lorentzOneTwoTuple lorentzOneTwoNegVec
      (0 + lorentzPellVec m) τ =
      (4 : ℂ) * Complex.exp (Real.pi * Complex.I * (4 : ℂ) * (τ : ℂ)) := by
  obtain ⟨hz01, hz11, hz21, hz31, -, -, -, -⟩ := zmod_four_step
  rw [zero_add, indefThetaTerm_def, indefThetaKernel_def]
  have hself : lorentzOneTwoForm (lorentzPellVec m) (lorentzPellVec m) = 4 := by
    simp only [lorentzOneTwoForm_apply, lorentzPellVec_def, Matrix.cons_val]
    linear_combination 4 * pellPair_sq_sub_two_mul_sq m
  have hwv : windingSum lorentzOneTwoForm lorentzOneTwoTuple lorentzOneTwoNegVec = 0 := by
    rw [windingSum_def, sum_zmod_four, hz01, hz11, hz21, hz31]
    have hv0 : lorentzOneTwoForm lorentzOneTwoNegVec (lorentzOneTwoTuple 0) = -1 := by
      simp [lorentzOneTwoNegVec_def]
    have hv1 : lorentzOneTwoForm lorentzOneTwoNegVec (lorentzOneTwoTuple 1) = -2 := by
      simp [lorentzOneTwoNegVec_def]
    have hv2 : lorentzOneTwoForm lorentzOneTwoNegVec (lorentzOneTwoTuple 2) = 4 := by
      simp [lorentzOneTwoNegVec_def]
    have hv3 : lorentzOneTwoForm lorentzOneTwoNegVec (lorentzOneTwoTuple 3) = 0 := by
      simp [lorentzOneTwoNegVec_def]
    rw [hv0, hv1, hv2, hv3, Real.sign_zero, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
      Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hwm : windingSum lorentzOneTwoForm lorentzOneTwoTuple (lorentzPellVec m) = 4 := by
    rw [windingSum_def, sum_zmod_four]
    have hsign (j : ZMod 4) :
        Real.sign (lorentzOneTwoForm (lorentzPellVec m) (lorentzOneTwoTuple j)) = 1 :=
      Real.sign_of_pos (lorentzOneTwoForm_lorentzPellVec_tuple_pos m j)
    rw [hsign 0, hsign (0 + 1), hsign 1, hsign (1 + 1), hsign 2, hsign (2 + 1), hsign 3,
      hsign (3 + 1)]; norm_num
  rw [hself, hwv, hwm]; norm_num

/-- For every `τ : UpperHalfPlane`, the `(1, 2)` indefinite theta summands of `lorentzOneTwoForm`
with respect to `lorentzOneTwoTuple` and `lorentzOneTwoNegVec` fail to be summable over
`lorentzOneTwoEvenLattice`. -/
theorem not_summable_indefThetaTerm_lorentzOneTwoEvenLattice (τ : UpperHalfPlane) :
    ¬ Summable fun l : lorentzOneTwoEvenLattice ↦
      indefThetaTerm lorentzOneTwoForm lorentzOneTwoTuple lorentzOneTwoNegVec
        (0 + (l : Fin 3 → ℝ)) τ :=
  not_summable_of_const_subseq injective_lorentzPellSubtype
    (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) fun m ↦ indefThetaTerm_lorentzPellVec m τ

/-- For every `τ : UpperHalfPlane`, the norms of the `(1, 2)` indefinite theta summands of
`lorentzOneTwoForm` fail to be summable over `lorentzOneTwoEvenLattice`. -/
theorem not_summable_norm_indefThetaTerm_lorentzOneTwoEvenLattice (τ : UpperHalfPlane) :
    ¬ Summable fun l : lorentzOneTwoEvenLattice ↦
      ‖indefThetaTerm lorentzOneTwoForm lorentzOneTwoTuple lorentzOneTwoNegVec
        (0 + (l : Fin 3 → ℝ)) τ‖ :=
  fun h ↦ not_summable_indefThetaTerm_lorentzOneTwoEvenLattice τ h.of_norm

/-- In signature `(1, 2)` on `Fin 3 → ℝ`, there exist a symmetric non-degenerate bilinear form `B`,
an even integral full `ℤ`-lattice `L`, `μ ∈ B.dualSubmodule L`, an injective pairwise non-parallel
tuple `C : ZMod 4 → Fin 3 → ℝ` of nonzero vectors satisfying `NoThreeConsecutiveNull` and
`IncidenceOne`–`IncidenceThree`, `v ∈ negCone B`, and an injective sequence `x : ℕ → L` with
`μ + x m ∈ regSet B C` such that neither `indefThetaTerm B C v (μ + l) τ` nor its norm is summable
over `l : L`. -/
theorem exists_regSet_even_lattice_not_summable_indefThetaTerm :
    ∃ (B : BilinForm ℝ (Fin 3 → ℝ)) (L : Submodule ℤ (Fin 3 → ℝ))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (C : ZMod 4 → Fin 3 → ℝ) (v μ : Fin 3 → ℝ) (x : ℕ → L),
      B.IsSymm ∧ B.Nondegenerate ∧
      sigPos B.toQuadraticMap = 1 ∧ sigNeg B.toQuadraticMap = 2 ∧
      L ≤ B.dualSubmodule L ∧ (∀ y ∈ L, ∃ m : ℤ, B y y = 2 * m) ∧
      μ ∈ B.dualSubmodule L ∧
      (∀ j : ZMod 4, C j ≠ 0) ∧ Function.Injective C ∧ PairwiseNonParallel C ∧
      NoThreeConsecutiveNull B C ∧
      IncidenceOne B C ∧ IncidenceTwo B C ∧ IncidenceThree B C ∧
      v ∈ negCone B ∧ Function.Injective x ∧
      (∀ m : ℕ, μ + (x m : Fin 3 → ℝ) ∈ regSet B C) ∧
      ∀ τ : UpperHalfPlane,
        ¬ Summable (fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : Fin 3 → ℝ)) τ‖) ∧
          ¬ Summable (fun l : L ↦ indefThetaTerm B C v (μ + (l : Fin 3 → ℝ)) τ) := by
  obtain ⟨hne, hinj, hpnp, hno3, hI1, hI2, hI3, hv⟩ := lorentzOneTwoTuple_properties
  exact ⟨lorentzOneTwoForm, lorentzOneTwoEvenLattice, inferInstance, inferInstance,
    lorentzOneTwoTuple, lorentzOneTwoNegVec, 0,
    fun m ↦ ⟨lorentzPellVec m, lorentzPellVec_mem_lattice m⟩,
    isSymm_lorentzOneTwoForm, nondegenerate_lorentzOneTwoForm, sigPos_lorentzOneTwoForm,
    sigNeg_lorentzOneTwoForm, lorentzOneTwoEvenLattice_le_dualSubmodule,
    fun y hy ↦ exists_even_lorentzOneTwoEvenLattice hy,
    zero_mem_dualSubmodule_lorentzOneTwoEvenLattice, hne, hinj, hpnp, hno3, hI1, hI2, hI3, hv,
    injective_lorentzPellSubtype,
    fun m ↦ by simpa only [zero_add] using lorentzPellVec_mem_regSet m, fun τ ↦
      ⟨not_summable_norm_indefThetaTerm_lorentzOneTwoEvenLattice τ,
        not_summable_indefThetaTerm_lorentzOneTwoEvenLattice τ⟩⟩

end CounterexampleLorentzPell

end Papers.arxiv_2302_14761
