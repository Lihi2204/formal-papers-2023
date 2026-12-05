module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Dimension Qudit Stabilizer Codes and the Code Graph

Formalization of Section 2.1 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 386–453) of
Matthew Buican and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and Topological Surfaces*
(`arXiv:2311.13680v1`), proved from standard Lean axioms.

- Single-qudit shift/phase operators, roots of unity, and Pauli phase roots (`pauliPhaseOrder`,
  `pauliHalfRoot`).
- Multi-qudit Weyl–Heisenberg operators `multiWeyl`, scalar subgroup `pauliScalarSubgroup`, and
  unitary generalized Pauli group `pauliGroup` (`pauliGroup_eq_closure`).
- Abelianized group `AbelianPauli`, projection `pauliProj`, center quotient
  `pauliGroupQuotientCenterEquiv`, nondegenerate pairing `symplecticPairing` (with uniform form
  `uniformSymplecticForm`), and commutation law `pauliGroup_mul_comm`.
- Symplectic orthogonal complement `symplecticOrthogonal`, `IsSymplecticIsotropic`,
  `IsSymplecticLagrangian`, stabilizer codes `IsStabilizerSubgroup`, `codeSubspace`,
  `codeProjector`, trace-dimension formula `finrank_codeSubspace`, self-dual error detection
  `selfDualStabilizer_detects_error`, lifting `exists_stabilizerSubgroup_lift`, Pauli conjugacy
  `exists_pauli_conj_of_stabilizerAbelianSubgroup_eq`, and code graph `codeGraph`.
-/

public section

namespace Papers.arxiv_2311_13680

open scoped Matrix

/-! ### 1. Single-qudit operators, roots of unity, and Pauli phase roots -/

theorem rootOfUnity_eq_expCircle {N : ℕ} (x : ZMod N) :
    WeylHeisenberg.rootOfUnity x = TauCeti.expCircle (ZMod.toRatAddCircle N x) := by
  rw [WeylHeisenberg.rootOfUnity_def, ZMod.toRatAddCircle_apply, TauCeti.expCircle_coe]
  push_cast; ring_nf

@[simp]
theorem norm_rootOfUnity {N : ℕ} (x : ZMod N) : ‖WeylHeisenberg.rootOfUnity x‖ = 1 := by
  rw [rootOfUnity_eq_expCircle]; exact TauCeti.norm_expCircle _

/-- Unit-circle element corresponding to `WeylHeisenberg.rootOfUnity x`. -/
noncomputable def rootOfUnityCircle {N : ℕ} (x : ZMod N) : Circle :=
  ⟨WeylHeisenberg.rootOfUnity x, mem_sphere_zero_iff_norm.mpr (norm_rootOfUnity x)⟩

@[simp]
theorem coe_rootOfUnityCircle {N : ℕ} (x : ZMod N) :
    (rootOfUnityCircle x : ℂ) = WeylHeisenberg.rootOfUnity x := by rfl

theorem isPrimitiveRoot_rootOfUnity_one (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (WeylHeisenberg.rootOfUnity (1 : ZMod N)) N := by
  have h1 : ZMod.toRatAddCircle N (1 : ZMod N) = ((1 / N : ℚ) : AddCircle (1 : ℚ)) := by
    simpa using ZMod.toRatAddCircle_natCast (n := N) 1
  rw [rootOfUnity_eq_expCircle, h1]; exact TauCeti.isPrimitiveRoot_expCircle N (NeZero.ne N)

theorem quditShift_mulVec_single (d₀ : ℕ) [NeZero d₀] (j : ZMod d₀) :
    (Matrix.quditShift d₀).mulVec (Pi.single j 1) = Pi.single (j + 1) 1 := by
  ext y; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [Pi.single_apply]
  · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

theorem quditPhase_mulVec_single (d₀ : ℕ) [NeZero d₀] (j : ZMod d₀) :
    (Matrix.quditPhase d₀).mulVec (Pi.single j 1) =
      WeylHeisenberg.rootOfUnity j • Pi.single j 1 := by
  ext y; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · by_cases hy : y = j <;> simp [hy]
  · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

theorem quditShift_pow_self (d₀ : ℕ) [NeZero d₀] : Matrix.quditShift d₀ ^ d₀ = 1 :=
  Matrix.quditShift_pow_self

theorem quditPhase_pow_self (d₀ : ℕ) [NeZero d₀] : Matrix.quditPhase d₀ ^ d₀ = 1 :=
  Matrix.quditPhase_pow_self

theorem quditPhase_mul_quditShift (d₀ : ℕ) [NeZero d₀] :
    Matrix.quditPhase d₀ * Matrix.quditShift d₀ =
      WeylHeisenberg.rootOfUnity (1 : ZMod d₀) •
        (Matrix.quditShift d₀ * Matrix.quditPhase d₀) := by
  rw [← Matrix.weylHeisenberg_zero_one, ← Matrix.weylHeisenberg_one_zero,
    Matrix.weylHeisenberg_mul_comm]; simp

/-- Order of the Pauli scalar phase root on a `d₀`-qudit (`2 * d₀` if even, `d₀` if odd). -/
def pauliPhaseOrder (d₀ : ℕ) : ℕ := if Even d₀ then 2 * d₀ else d₀

theorem pauliPhaseOrder_def (d₀ : ℕ) :
    pauliPhaseOrder d₀ = if Even d₀ then 2 * d₀ else d₀ := by rfl

@[simp]
theorem pauliPhaseOrder_of_even {d₀ : ℕ} (h : Even d₀) : pauliPhaseOrder d₀ = 2 * d₀ := by
  rw [pauliPhaseOrder_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]

@[simp]
theorem pauliPhaseOrder_of_odd {d₀ : ℕ} (h : Odd d₀) : pauliPhaseOrder d₀ = d₀ := by
  rw [pauliPhaseOrder_def, ite_eq_right_iff.mpr fun h' ↦ (Nat.not_even_iff_odd.mpr h h').elim]

/-- `pauliPhaseOrder d₀` is nonzero whenever `d₀` is nonzero. -/
instance instNeZeroPauliPhaseOrder (d₀ : ℕ) [NeZero d₀] : NeZero (pauliPhaseOrder d₀) :=
  ⟨by rw [pauliPhaseOrder_def]; split_ifs
      · exact mul_ne_zero (by decide) (NeZero.ne d₀)
      · exact NeZero.ne d₀⟩

/-- Canonical scalar phase generator `pauliHalfRoot d₀` of order `pauliPhaseOrder d₀`. -/
noncomputable def pauliHalfRoot (d₀ : ℕ) : ℂ :=
  WeylHeisenberg.rootOfUnity (1 : ZMod (pauliPhaseOrder d₀))

theorem pauliHalfRoot_def (d₀ : ℕ) :
    pauliHalfRoot d₀ = WeylHeisenberg.rootOfUnity (1 : ZMod (pauliPhaseOrder d₀)) := by rfl

theorem isPrimitiveRoot_pauliHalfRoot (d₀ : ℕ) [NeZero d₀] :
    IsPrimitiveRoot (pauliHalfRoot d₀) (pauliPhaseOrder d₀) :=
  isPrimitiveRoot_rootOfUnity_one (pauliPhaseOrder d₀)

theorem pauliHalfRoot_pow_phaseOrder (d₀ : ℕ) [NeZero d₀] :
    pauliHalfRoot d₀ ^ pauliPhaseOrder d₀ = 1 :=
  (isPrimitiveRoot_pauliHalfRoot d₀).pow_eq_one

@[simp]
theorem norm_pauliHalfRoot (d₀ : ℕ) : ‖pauliHalfRoot d₀‖ = 1 := norm_rootOfUnity _

theorem pauliHalfRoot_mem_circle (d₀ : ℕ) : pauliHalfRoot d₀ ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.mpr (norm_pauliHalfRoot d₀)

/-- `pauliHalfRoot d₀` packaged as an element of `Circle`. -/
noncomputable def pauliHalfRootCircle (d₀ : ℕ) : Circle :=
  ⟨pauliHalfRoot d₀, pauliHalfRoot_mem_circle d₀⟩

@[simp]
theorem coe_pauliHalfRootCircle (d₀ : ℕ) :
    (pauliHalfRootCircle d₀ : ℂ) = pauliHalfRoot d₀ := by rfl

theorem pauliHalfRoot_of_odd {d₀ : ℕ} (h : Odd d₀) :
    pauliHalfRoot d₀ = WeylHeisenberg.rootOfUnity (1 : ZMod d₀) := by
  rw [pauliHalfRoot_def, pauliPhaseOrder_of_odd h]

theorem pauliHalfRoot_sq_of_even (d₀ : ℕ) [NeZero d₀] (h : Even d₀) :
    pauliHalfRoot d₀ ^ 2 = WeylHeisenberg.rootOfUnity (1 : ZMod d₀) := by
  have hd : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
  rw [pauliHalfRoot_def, WeylHeisenberg.rootOfUnity_pow, mul_one, rootOfUnity_eq_expCircle,
    rootOfUnity_eq_expCircle]
  have h1 := ZMod.toRatAddCircle_natCast (n := pauliPhaseOrder d₀) 2
  have h2 : ZMod.toRatAddCircle d₀ (1 : ZMod d₀) = ((1 / d₀ : ℚ) : AddCircle (1 : ℚ)) := by
    simpa using ZMod.toRatAddCircle_natCast (n := d₀) 1
  rw [h1, pauliPhaseOrder_of_even h, h2]; congr 2; push_cast; field_simp [hd]

theorem pauliHalfRoot_pow_self_of_even (d₀ : ℕ) [NeZero d₀] (h : Even d₀) :
    pauliHalfRoot d₀ ^ d₀ = -1 := by
  have hd : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
  rw [pauliHalfRoot_def, WeylHeisenberg.rootOfUnity_pow, mul_one, rootOfUnity_eq_expCircle,
    ZMod.toRatAddCircle_natCast (n := pauliPhaseOrder d₀) d₀, pauliPhaseOrder_of_even h]
  have hhalf : ((d₀ : ℚ) / ((2 * d₀ : ℕ) : ℚ) : AddCircle (1 : ℚ)) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by congr 1; push_cast; field_simp [hd]
  rw [hhalf, TauCeti.expCircle_one_div_two]

theorem exists_pauliHalfRoot_pow_eq_rootOfUnity {d₀ : ℕ} [NeZero d₀] (x : ZMod d₀) :
    ∃ k : ℕ, pauliHalfRoot d₀ ^ k = WeylHeisenberg.rootOfUnity x := by
  have hx : WeylHeisenberg.rootOfUnity x = WeylHeisenberg.rootOfUnity (1 : ZMod d₀) ^ x.val := by
    rw [WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]
  rcases Nat.even_or_odd d₀ with he | ho
  · exact ⟨2 * x.val, by rw [pow_mul, pauliHalfRoot_sq_of_even d₀ he, hx]⟩
  · exact ⟨x.val, by rw [pauliHalfRoot_of_odd ho, hx]⟩

/-! ### 2. Multi-qudit Weyl–Heisenberg operators and generalized Pauli group -/

/-- Computational basis index type `∀ i, ZMod (d i)` for qudits of dimensions `d`. -/
abbrev QuditBasis {ι : Type*} (d : ι → ℕ) : Type _ := ∀ i : ι, ZMod (d i)

/-- Additive phase-space group `(∀ i, ZMod (d i)) × (∀ i, ZMod (d i))` of abelianized Paulis. -/
abbrev AbelianPauli {ι : Type*} (d : ι → ℕ) : Type _ :=
  (∀ i : ι, ZMod (d i)) × (∀ i : ι, ZMod (d i))

/-- Subgroup of `Circle` generated by all site Pauli half-roots `pauliHalfRoot (d i)`. -/
noncomputable def pauliScalarSubgroup {ι : Type*} (d : ι → ℕ) : Subgroup Circle :=
  Subgroup.closure {u : Circle | ∃ i : ι, (u : ℂ) = pauliHalfRoot (d i)}

theorem pauliScalarSubgroup_def {ι : Type*} (d : ι → ℕ) :
    pauliScalarSubgroup d =
      Subgroup.closure {u : Circle | ∃ i : ι, (u : ℂ) = pauliHalfRoot (d i)} := by rfl

theorem pauliHalfRootCircle_mem_pauliScalarSubgroup {ι : Type*} (d : ι → ℕ) (i : ι) :
    pauliHalfRootCircle (d i) ∈ pauliScalarSubgroup d := Subgroup.subset_closure ⟨i, rfl⟩

theorem rootOfUnityCircle_mem_pauliScalarSubgroup {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)]
    (i : ι) (x : ZMod (d i)) : rootOfUnityCircle x ∈ pauliScalarSubgroup d := by
  obtain ⟨k, hk⟩ := exists_pauliHalfRoot_pow_eq_rootOfUnity x
  have heq : rootOfUnityCircle x = pauliHalfRootCircle (d i) ^ k := by ext; simp [hk.symm]
  exact heq ▸ pow_mem (pauliHalfRootCircle_mem_pauliScalarSubgroup d i) k

private lemma expCircle_sum {α : Type*} (s : Finset α) (f : α → AddCircle (1 : ℚ)) :
    TauCeti.expCircle (∑ a ∈ s, f a) = ∏ a ∈ s, TauCeti.expCircle (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, TauCeti.expCircle.map_add_eq_mul, Finset.prod_insert ha, ih]

private lemma coe_circle_prod {α : Type*} (s : Finset α) (f : α → Circle) :
    ((∏ a ∈ s, f a : Circle) : ℂ) = ∏ a ∈ s, (f a : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Circle.coe_mul, Finset.prod_insert ha, ih]

/-- `pauliScalarSubgroup d` is finite for any finite `ι` with nonzero dimensions `d i`. -/
instance instFinitePauliScalarSubgroup {ι : Type*} [Finite ι] (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Finite (pauliScalarSubgroup d) := by
  cases nonempty_fintype ι; classical
  let φ : Multiplicative (∀ i : ι, ZMod (pauliPhaseOrder (d i))) →* Circle :=
    { toFun := fun f ↦ ∏ i : ι, rootOfUnityCircle (Multiplicative.toAdd f i)
      map_one' := by ext; rw [coe_circle_prod]; simp
      map_mul' := fun f g ↦ by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        ext; simp [WeylHeisenberg.rootOfUnity_add] }
  have hle : pauliScalarSubgroup d ≤ φ.range := by
    rw [pauliScalarSubgroup_def, Subgroup.closure_le]; rintro u ⟨i, hu⟩
    let one_i : ∀ j : ι, ZMod (pauliPhaseOrder (d j)) := Pi.single i 1
    refine ⟨Multiplicative.ofAdd one_i, Subtype.ext ?_⟩
    change ((∏ j : ι, rootOfUnityCircle (one_i j) : Circle) : ℂ) = (u : ℂ)
    rw [coe_circle_prod, hu, Finset.prod_eq_single i]
    · simp [one_i, pauliHalfRoot_def]
    · intro j _ hji; simp [one_i, Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have : Finite φ.range := Set.finite_range φ
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

section MultiWeyl

variable {ι : Type*} [Fintype ι]

private lemma piKronecker_smul {α : ι → Type*} (c : ι → ℂ) (M : ∀ i, Matrix (α i) (α i) ℂ) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

/-- Multi-qudit Weyl–Heisenberg operator `⨂ᵢ (Xᵢ^{αᵢ} Zᵢ^{βᵢ})` on `QuditBasis d`. -/
noncomputable def multiWeyl (d : ι → ℕ) [∀ i, NeZero (d i)] (α β : ∀ i, ZMod (d i)) :
    Matrix (QuditBasis d) (QuditBasis d) ℂ :=
  Matrix.piKronecker fun i ↦ Matrix.weylHeisenberg (α i) (β i)

theorem multiWeyl_def (d : ι → ℕ) [∀ i, NeZero (d i)] (α β : ∀ i, ZMod (d i)) :
    multiWeyl d α β = Matrix.piKronecker fun i ↦ Matrix.weylHeisenberg (α i) (β i) := by rfl

@[simp]
theorem multiWeyl_apply (d : ι → ℕ) [∀ i, NeZero (d i)] (α β σ τ : ∀ i, ZMod (d i)) :
    multiWeyl d α β σ τ = ∏ i, Matrix.weylHeisenberg (α i) (β i) (σ i) (τ i) := by
  rw [multiWeyl_def, Matrix.piKronecker_apply]

@[simp]
theorem multiWeyl_zero_zero (d : ι → ℕ) [∀ i, NeZero (d i)] : multiWeyl d 0 0 = 1 := by
  simp [multiWeyl_def]

theorem multiWeyl_conjTranspose (d : ι → ℕ) [∀ i, NeZero (d i)] (α β : ∀ i, ZMod (d i)) :
    (multiWeyl d α β)ᴴ =
      TauCeti.expCircle (∑ i, ZMod.toRatAddCircle (d i) (α i * β i)) •
        multiWeyl d (-α) (-β) := by
  rw [multiWeyl_def, Matrix.piKronecker_conjTranspose]
  simp_rw [Matrix.weylHeisenberg_conjTranspose]
  rw [piKronecker_smul, expCircle_sum]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ rootOfUnity_eq_expCircle _

private lemma expCircle_sum_toRatAddCircle_mem_pauliScalarSubgroup (d : ι → ℕ)
    [∀ i, NeZero (d i)] (f : ∀ i, ZMod (d i)) :
    ∃ c ∈ pauliScalarSubgroup d,
      (c : ℂ) = TauCeti.expCircle (∑ i, ZMod.toRatAddCircle (d i) (f i)) :=
  ⟨∏ i : ι, rootOfUnityCircle (f i),
    prod_mem fun i _ ↦ rootOfUnityCircle_mem_pauliScalarSubgroup d i (f i),
    by rw [coe_circle_prod, expCircle_sum]
       exact Finset.prod_congr rfl fun i _ ↦ rootOfUnity_eq_expCircle (f i)⟩

end MultiWeyl

section MultiWeylAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem multiWeyl_mul (d : ι → ℕ) [∀ i, NeZero (d i)] (α₁ β₁ α₂ β₂ : ∀ i, ZMod (d i)) :
    multiWeyl d α₁ β₁ * multiWeyl d α₂ β₂ =
      TauCeti.expCircle (∑ i, ZMod.toRatAddCircle (d i) (α₂ i * β₁ i)) •
        multiWeyl d (α₁ + α₂) (β₁ + β₂) := by
  rw [multiWeyl_def, multiWeyl_def, Matrix.piKronecker_mul]; simp_rw [Matrix.weylHeisenberg_mul]
  rw [piKronecker_smul, expCircle_sum]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ rootOfUnity_eq_expCircle _

theorem multiWeyl_mul_comm (d : ι → ℕ) [∀ i, NeZero (d i)] (α₁ β₁ α₂ β₂ : ∀ i, ZMod (d i)) :
    multiWeyl d α₁ β₁ * multiWeyl d α₂ β₂ =
      TauCeti.expCircle (∑ i, ZMod.toRatAddCircle (d i) (β₁ i * α₂ i - α₁ i * β₂ i)) •
        (multiWeyl d α₂ β₂ * multiWeyl d α₁ β₁) := by
  rw [multiWeyl_mul, multiWeyl_mul, smul_smul, ← TauCeti.expCircle.map_add_eq_mul,
    add_comm α₂ α₁, add_comm β₂ β₁]
  congr 2; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_add]; congr 1; ring

@[simp]
theorem multiWeyl_conjTranspose_mul_self (d : ι → ℕ) [∀ i, NeZero (d i)]
    (α β : ∀ i, ZMod (d i)) : (multiWeyl d α β)ᴴ * multiWeyl d α β = 1 := by
  rw [multiWeyl_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]; simp

@[simp]
theorem multiWeyl_mul_conjTranspose_self (d : ι → ℕ) [∀ i, NeZero (d i)]
    (α β : ∀ i, ZMod (d i)) : multiWeyl d α β * (multiWeyl d α β)ᴴ = 1 := by
  rw [multiWeyl_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]; simp

theorem trace_conjTranspose_multiWeyl_mul (d : ι → ℕ) [∀ i, NeZero (d i)]
    (α₁ β₁ α₂ β₂ : ∀ i, ZMod (d i)) :
    ((multiWeyl d α₁ β₁)ᴴ * multiWeyl d α₂ β₂).trace =
      if α₁ = α₂ ∧ β₁ = β₂ then ∏ i : ι, (d i : ℂ) else 0 := by
  rw [multiWeyl_def, multiWeyl_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
    Matrix.trace_piKronecker]; simp_rw [Matrix.trace_conjTranspose_weylHeisenberg_mul]
  by_cases h : α₁ = α₂ ∧ β₁ = β₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : ι, ¬ (α₁ i = α₂ i ∧ β₁ i = β₂ i) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem trace_multiWeyl (d : ι → ℕ) [∀ i, NeZero (d i)] (α β : ∀ i, ZMod (d i)) :
    (multiWeyl d α β).trace = if α = 0 ∧ β = 0 then ∏ i : ι, (d i : ℂ) else 0 := by
  simpa [eq_comm] using trace_conjTranspose_multiWeyl_mul d 0 0 α β

end MultiWeylAlgebra

section MultiWeylUniqueness

variable {ι : Type*} [Fintype ι]

theorem smul_multiWeyl_eq_iff (d : ι → ℕ) [∀ i, NeZero (d i)] {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0)
    (α₁ β₁ α₂ β₂ : ∀ i, ZMod (d i)) :
    c₁ • multiWeyl d α₁ β₁ = c₂ • multiWeyl d α₂ β₂ ↔ c₁ = c₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  classical
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have htr := congrArg (fun M ↦ ((multiWeyl d α₁ β₁)ᴴ * M).trace) h
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_conjTranspose_multiWeyl_mul,
    smul_eq_mul] at htr
  have hprod : (∏ i : ι, (d i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (d i))
  by_cases hab : α₁ = α₂ ∧ β₁ = β₂
  · simp only [hab] at htr; exact ⟨mul_right_cancel₀ hprod htr, hab.1, hab.2⟩
  · simp only [hab, ↓reduceIte, mul_zero] at htr; exact (mul_ne_zero hc₁ hprod htr).elim

theorem circle_smul_multiWeyl_eq_iff (d : ι → ℕ) [∀ i, NeZero (d i)] (c₁ c₂ : Circle)
    (α₁ β₁ α₂ β₂ : ∀ i, ZMod (d i)) :
    (c₁ : ℂ) • multiWeyl d α₁ β₁ = (c₂ : ℂ) • multiWeyl d α₂ β₂ ↔
      c₁ = c₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  rw [smul_multiWeyl_eq_iff d (Circle.coe_ne_zero c₁)]; exact and_congr_left' Subtype.ext_iff.symm

theorem multiWeyl_injective (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Function.Injective (fun p : AbelianPauli d ↦ multiWeyl d p.1 p.2) := by
  intro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  have h' : (1 : ℂ) • multiWeyl d α₁ β₁ = (1 : ℂ) • multiWeyl d α₂ β₂ := by simpa using h
  obtain ⟨_, rfl, rfl⟩ := (smul_multiWeyl_eq_iff d one_ne_zero α₁ β₁ α₂ β₂).mp h'; rfl

end MultiWeylUniqueness

section PauliGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem multiWeyl_mem_unitaryGroup (d : ι → ℕ) [∀ i, NeZero (d i)] (α β : ∀ i, ZMod (d i)) :
    multiWeyl d α β ∈ Matrix.unitaryGroup (QuditBasis d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (multiWeyl_mul_conjTranspose_self d α β)

private lemma circle_smul_multiWeyl_mem_unitaryGroup (d : ι → ℕ) [∀ i, NeZero (d i)]
    (c : Circle) (α β : ∀ i, ZMod (d i)) :
    (c : ℂ) • multiWeyl d α β ∈ Matrix.unitaryGroup (QuditBasis d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    smul_mul_smul, multiWeyl_mul_conjTranspose_self]
  have hc : (c : ℂ) * star (c : ℂ) = 1 := by
    rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  rw [hc, one_smul]

/-- Concrete unitary generalized Pauli group on `QuditBasis d`. -/
def pauliGroup (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Subgroup (Matrix.unitaryGroup (QuditBasis d) ℂ) where
  carrier := {U | ∃ c ∈ pauliScalarSubgroup d, ∃ α β : ∀ i, ZMod (d i),
    U.1 = (c : ℂ) • multiWeyl d α β}
  one_mem' := ⟨1, one_mem _, 0, 0, by simp⟩
  mul_mem' := by
    rintro U₁ U₂ ⟨c₁, hc₁, α₁, β₁, h₁⟩ ⟨c₂, hc₂, α₂, β₂, h₂⟩
    obtain ⟨c₀, hc₀, hc₀_eq⟩ :=
      expCircle_sum_toRatAddCircle_mem_pauliScalarSubgroup d (fun i ↦ α₂ i * β₁ i)
    refine ⟨c₁ * c₂ * c₀, mul_mem (mul_mem hc₁ hc₂) hc₀, α₁ + α₂, β₁ + β₂, ?_⟩
    change U₁.1 * U₂.1 = _; rw [h₁, h₂, smul_mul_smul, multiWeyl_mul, ← hc₀_eq, smul_smul]
    push_cast; rfl
  inv_mem' := by
    rintro U ⟨c, hc, α, β, hU⟩
    obtain ⟨c₀, hc₀, hc₀_eq⟩ :=
      expCircle_sum_toRatAddCircle_mem_pauliScalarSubgroup d (fun i ↦ α i * β i)
    refine ⟨c⁻¹ * c₀, mul_mem (inv_mem hc) hc₀, -α, -β, ?_⟩
    change (U.1)ᴴ = _; rw [hU, Matrix.conjTranspose_smul, multiWeyl_conjTranspose, ← hc₀_eq,
      smul_smul, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]

@[simp]
theorem mem_pauliGroup_iff (d : ι → ℕ) [∀ i, NeZero (d i)]
    {U : Matrix.unitaryGroup (QuditBasis d) ℂ} :
    U ∈ pauliGroup d ↔ ∃ c ∈ pauliScalarSubgroup d, ∃ α β : ∀ i, ZMod (d i),
      U.1 = (c : ℂ) • multiWeyl d α β := by rfl

/-- Constructor building an element of `pauliGroup d` from `(c, α, β)`. -/
noncomputable def mkPauli (d : ι → ℕ) [∀ i, NeZero (d i)]
    (c : Circle) (hc : c ∈ pauliScalarSubgroup d) (α β : ∀ i, ZMod (d i)) : pauliGroup d :=
  ⟨⟨(c : ℂ) • multiWeyl d α β, circle_smul_multiWeyl_mem_unitaryGroup d c α β⟩, c, hc, α, β, rfl⟩

@[simp]
theorem mkPauli_coe_matrix (d : ι → ℕ) [∀ i, NeZero (d i)]
    (c : Circle) (hc : c ∈ pauliScalarSubgroup d) (α β : ∀ i, ZMod (d i)) :
    (mkPauli d c hc α β).1.1 = (c : ℂ) • multiWeyl d α β := by rfl

/-- `pauliGroup d` is finite for any finite index set `ι` with nonzero dimensions `d i`. -/
instance instFinitePauliGroup (d : ι → ℕ) [∀ i, NeZero (d i)] : Finite (pauliGroup d) :=
  Finite.of_surjective (fun p : pauliScalarSubgroup d × AbelianPauli d ↦
    mkPauli d p.1.1 p.1.2 p.2.1 p.2.2) fun ⟨_, c, hc, α, β, hU⟩ ↦
      ⟨⟨⟨c, hc⟩, α, β⟩, Subtype.ext (Subtype.ext hU.symm)⟩

/-- Single-site Pauli scalar unitary `(pauliHalfRoot (d i)) • 1` in `unitaryGroup`. -/
noncomputable def singleSiteScalar (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) :
    Matrix.unitaryGroup (QuditBasis d) ℂ :=
  ⟨(pauliHalfRootCircle (d i) : ℂ) • 1, by
    simpa using circle_smul_multiWeyl_mem_unitaryGroup d (pauliHalfRootCircle (d i)) 0 0⟩

@[simp]
theorem coe_singleSiteScalar (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) :
    (singleSiteScalar d i).1 = pauliHalfRoot (d i) • 1 := by rfl

/-- Single-site shift unitary `X_i` lifted to `QuditBasis d`. -/
noncomputable def singleSiteX (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) :
    Matrix.unitaryGroup (QuditBasis d) ℂ :=
  ⟨Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditShift (d i)), by
    rw [Matrix.mem_unitaryGroup_iff]
    change Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditShift (d i)) *
        (Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditShift (d i)))ᴴ = 1
    rw [← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul,
      ← Matrix.weylHeisenberg_one_zero, Matrix.weylHeisenberg_mul_conjTranspose_self,
      Matrix.subsystemLift_one]⟩

@[simp]
theorem coe_singleSiteX (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) :
    (singleSiteX d i).1 =
      Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditShift (d i)) := by rfl

/-- Single-site phase unitary `Z_i` lifted to `QuditBasis d`. -/
noncomputable def singleSiteZ (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) :
    Matrix.unitaryGroup (QuditBasis d) ℂ :=
  ⟨Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditPhase (d i)), by
    rw [Matrix.mem_unitaryGroup_iff]
    change Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditPhase (d i)) *
        (Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditPhase (d i)))ᴴ = 1
    rw [← Matrix.subsystemLift_conjTranspose, ← Matrix.weylHeisenberg_zero_one,
      ← Matrix.subsystemLift_mul, Matrix.weylHeisenberg_mul_conjTranspose_self,
      Matrix.subsystemLift_one]⟩

@[simp]
theorem coe_singleSiteZ (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) :
    (singleSiteZ d i).1 =
      Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.quditPhase (d i)) := by rfl

theorem subsystemLift_weylHeisenberg (d : ι → ℕ) [∀ i, NeZero (d i)] (i : ι) (u v : ZMod (d i)) :
    Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (Matrix.weylHeisenberg u v) =
      multiWeyl d (Pi.single i u) (Pi.single i v) := by
  ext σ τ; rw [Matrix.subsystemLift_apply, multiWeyl_apply]; split_ifs with h
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji, h j hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · push Not at h; obtain ⟨j, hji, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hji, hj])).symm

/-- `pauliGroup d` is generated by single-site phase scalars, shifts `singleSiteX`, and phases
`singleSiteZ`. -/
theorem pauliGroup_eq_closure (d : ι → ℕ) [∀ i, NeZero (d i)] :
    pauliGroup d = Subgroup.closure (Set.range (singleSiteScalar d) ∪
      (Set.range (singleSiteX d) ∪ Set.range (singleSiteZ d))) := by
  let G := Subgroup.closure
    (Set.range (singleSiteScalar d) ∪ (Set.range (singleSiteX d) ∪ Set.range (singleSiteZ d)))
  apply le_antisymm
  · rintro U ⟨c, hc, α, β, hU⟩
    let scHom : Circle →* Matrix.unitaryGroup (QuditBasis d) ℂ :=
      { toFun := fun u ↦ ⟨(u : ℂ) • 1,
          by simpa using circle_smul_multiWeyl_mem_unitaryGroup d u 0 0⟩
        map_one' := Subtype.ext (by change ((1 : Circle) : ℂ) • 1 = 1; simp)
        map_mul' := fun x y ↦ Subtype.ext (by
          change ((x * y : Circle) : ℂ) • 1 = (x : ℂ) • 1 * (y : ℂ) • 1
          rw [Circle.coe_mul, smul_mul_smul, one_mul]) }
    have hsc_le : pauliScalarSubgroup d ≤ G.comap scHom := by
      rw [pauliScalarSubgroup_def, Subgroup.closure_le]; rintro u ⟨i, hu⟩
      have heq : scHom u = singleSiteScalar d i := Subtype.ext (by simp [scHom, hu])
      exact Subgroup.mem_comap.mpr (heq ▸ Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
    have hsite : ∀ i : ι, (⟨multiWeyl d (Pi.single i (α i)) (Pi.single i (β i)),
        multiWeyl_mem_unitaryGroup d _ _⟩ : Matrix.unitaryGroup (QuditBasis d) ℂ) ∈ G := by
      intro i
      have hX : singleSiteX d i ∈ G := Subgroup.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))
      have hZ : singleSiteZ d i ∈ G := Subgroup.subset_closure (Or.inr (Or.inr ⟨i, rfl⟩))
      convert mul_mem (pow_mem hX (α i).val) (pow_mem hZ (β i).val) using 1; apply Subtype.ext
      change multiWeyl d _ _ = (singleSiteX d i).1 ^ (α i).val * (singleSiteZ d i).1 ^ (β i).val
      rw [coe_singleSiteX, coe_singleSiteZ, ← subsystemLift_weylHeisenberg,
        Matrix.weylHeisenberg_def, Matrix.subsystemLift_mul]
      have hpowLift : ∀ (A : Matrix (ZMod (d i)) (ZMod (d i)) ℂ) (k : ℕ),
          Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i (A ^ k) =
            (Matrix.subsystemLift (α := fun j ↦ ZMod (d j)) i A) ^ k := fun A k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Matrix.subsystemLift_mul, ih, pow_succ]
      rw [hpowLift, hpowLift]
    have hfinset : ∀ s : Finset ι,
        (⟨multiWeyl d (fun i ↦ if i ∈ s then α i else 0) (fun i ↦ if i ∈ s then β i else 0),
          multiWeyl_mem_unitaryGroup d _ _⟩ : Matrix.unitaryGroup (QuditBasis d) ℂ) ∈ G := by
      intro s; induction s using Finset.induction_on with
      | empty => convert one_mem G using 1; exact Subtype.ext (multiWeyl_zero_zero d)
      | insert j s hjs ih =>
        convert mul_mem (hsite j) ih using 1; apply Subtype.ext
        change multiWeyl d _ _ =
          multiWeyl d (Pi.single j (α j)) (Pi.single j (β j)) * multiWeyl d _ _
        rw [multiWeyl_mul]
        have hsum : ∑ i : ι, ZMod.toRatAddCircle (d i)
            ((if i ∈ s then α i else 0) * (Pi.single j (β j) : ∀ k, ZMod (d k)) i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hij : i = j; · { subst hij; simp [hjs] }; · simp [Pi.single_eq_of_ne hij]
        rw [hsum, TauCeti.expCircle.map_zero_eq_one, one_smul]
        congr 1 <;> (funext i; by_cases hij : i = j; · { subst hij; simp [hjs] }; · simp [hij])
    convert mul_mem (Subgroup.mem_comap.mp (hsc_le hc)) (hfinset Finset.univ) using 1
    exact Subtype.ext (by simpa [scHom] using hU)
  · rw [Subgroup.closure_le]; rintro U (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨pauliHalfRootCircle (d i), pauliHalfRootCircle_mem_pauliScalarSubgroup d i, 0, 0,
        by simp⟩
    · refine ⟨1, one_mem _, Pi.single i 1, 0, ?_⟩
      rw [coe_singleSiteX, Circle.coe_one, one_smul, ← Matrix.weylHeisenberg_one_zero,
        subsystemLift_weylHeisenberg, Pi.single_zero]
    · refine ⟨1, one_mem _, 0, Pi.single i 1, ?_⟩
      rw [coe_singleSiteZ, Circle.coe_one, one_smul, ← Matrix.weylHeisenberg_zero_one,
        subsystemLift_weylHeisenberg, Pi.single_zero]

/-! ### 3. Abelianized Pauli group, symplectic pairing, and Pauli commutation -/

private noncomputable def pauliCoords (d : ι → ℕ) [∀ i, NeZero (d i)] (g : pauliGroup d) :
    AbelianPauli d := (g.2.choose_spec.2.choose, g.2.choose_spec.2.choose_spec.choose)

private lemma pauliCoords_eq_of_eq (d : ι → ℕ) [∀ i, NeZero (d i)] {g : pauliGroup d}
    {c : Circle} {α β : ∀ i, ZMod (d i)} (h : g.1.1 = (c : ℂ) • multiWeyl d α β) :
    pauliCoords d g = (α, β) := by
  have hspec := g.2.choose_spec.2.choose_spec.choose_spec
  obtain ⟨_, hα, hβ⟩ := (circle_smul_multiWeyl_eq_iff d _ c _ _ α β).mp (hspec.symm.trans h)
  exact Prod.ext hα hβ

/-- Canonical surjective homomorphism projecting `pauliGroup d` modulo scalar phases onto
`Multiplicative (AbelianPauli d)`. -/
noncomputable def pauliProj (d : ι → ℕ) [∀ i, NeZero (d i)] :
    pauliGroup d →* Multiplicative (AbelianPauli d) where
  toFun g := Multiplicative.ofAdd (pauliCoords d g)
  map_one' := by rw [pauliCoords_eq_of_eq (c := 1) (α := 0) (β := 0) d (by simp)]; rfl
  map_mul' g₁ g₂ := by
    let c₁ := g₁.2.choose
    let α₁ := g₁.2.choose_spec.2.choose
    let β₁ := g₁.2.choose_spec.2.choose_spec.choose
    have h₁ : g₁.1.1 = (c₁ : ℂ) • multiWeyl d α₁ β₁ := g₁.2.choose_spec.2.choose_spec.choose_spec
    let c₂ := g₂.2.choose
    let α₂ := g₂.2.choose_spec.2.choose
    let β₂ := g₂.2.choose_spec.2.choose_spec.choose
    have h₂ : g₂.1.1 = (c₂ : ℂ) • multiWeyl d α₂ β₂ := g₂.2.choose_spec.2.choose_spec.choose_spec
    obtain ⟨c₀, _, hc₀⟩ :=
      expCircle_sum_toRatAddCircle_mem_pauliScalarSubgroup d (fun i ↦ α₂ i * β₁ i)
    have hmul : (g₁ * g₂).1.1 =
        ((c₁ * c₂ * c₀ : Circle) : ℂ) • multiWeyl d (α₁ + α₂) (β₁ + β₂) := by
      change g₁.1.1 * g₂.1.1 = _
      rw [h₁, h₂, smul_mul_smul, multiWeyl_mul, ← hc₀, smul_smul]; push_cast; rfl
    rw [pauliCoords_eq_of_eq d hmul, ← ofAdd_add]; rfl

theorem pauliProj_eq_of_eq (d : ι → ℕ) [∀ i, NeZero (d i)] {g : pauliGroup d} {c : Circle}
    {α β : ∀ i, ZMod (d i)} (h : g.1.1 = (c : ℂ) • multiWeyl d α β) :
    pauliProj d g = Multiplicative.ofAdd (α, β) :=
  congrArg Multiplicative.ofAdd (pauliCoords_eq_of_eq d h)

@[simp]
theorem pauliProj_mkPauli (d : ι → ℕ) [∀ i, NeZero (d i)] (c : Circle)
    (hc : c ∈ pauliScalarSubgroup d) (α β : ∀ i, ZMod (d i)) :
    pauliProj d (mkPauli d c hc α β) = Multiplicative.ofAdd (α, β) :=
  pauliProj_eq_of_eq (c := c) d rfl

theorem exists_circle_smul_multiWeyl_of_pauliProj (d : ι → ℕ) [∀ i, NeZero (d i)]
    (g : pauliGroup d) :
    ∃ c ∈ pauliScalarSubgroup d, g.1.1 = (c : ℂ) • multiWeyl d
      (Multiplicative.toAdd (pauliProj d g)).1 (Multiplicative.toAdd (pauliProj d g)).2 := by
  obtain ⟨c, hc, α, β, hg⟩ := g.2; rw [pauliProj_eq_of_eq d hg]; exact ⟨c, hc, hg⟩

theorem pauliProj_surjective (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Function.Surjective (pauliProj d) :=
  fun x ↦ ⟨mkPauli d 1 (one_mem _) (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2, by simp⟩

theorem mem_ker_pauliProj_iff (d : ι → ℕ) [∀ i, NeZero (d i)] (g : pauliGroup d) :
    g ∈ (pauliProj d).ker ↔ ∃ c ∈ pauliScalarSubgroup d, g.1.1 = (c : ℂ) • 1 := by
  rw [MonoidHom.mem_ker]; refine ⟨fun hg ↦ ?_, fun ⟨c, _, hg_eq⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hg_eq⟩ := exists_circle_smul_multiWeyl_of_pauliProj d g
    rw [hg] at hg_eq; exact ⟨c, hc, by simpa using hg_eq⟩
  · rw [pauliProj_eq_of_eq (c := c) (α := 0) (β := 0) d (by simpa using hg_eq)]; rfl

theorem trace_eq_zero_of_notMem_ker_pauliProj (d : ι → ℕ) [∀ i, NeZero (d i)]
    {g : pauliGroup d} (hg : g ∉ (pauliProj d).ker) : g.1.1.trace = 0 := by
  obtain ⟨c, _, hg_eq⟩ := exists_circle_smul_multiWeyl_of_pauliProj d g
  rw [hg_eq, Matrix.trace_smul, trace_multiWeyl]
  have hne : ¬ ((Multiplicative.toAdd (pauliProj d g)).1 = 0 ∧
      (Multiplicative.toAdd (pauliProj d g)).2 = 0) := fun ⟨h1, h2⟩ ↦
    hg (MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective (Prod.ext h1 h2)))
  simp [hne]

end PauliGroup

section Symplectic

variable {ι : Type*} [Fintype ι]

/-- Mixed-dimension $\mathbb{Q}/\mathbb{Z}$-valued symplectic pairing on `AbelianPauli d`. -/
def symplecticPairing (d : ι → ℕ) : AbelianPauli d →+ CharacterModule (AbelianPauli d) :=
  AddMonoidHom.mk'
    (fun u ↦ AddMonoidHom.mk'
      (fun v ↦ ∑ i : ι, ZMod.toRatAddCircle (d i) (u.2 i * v.1 i - u.1 i * v.2 i))
      fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    fun u₁ u₂ ↦ by
      ext v
      change ∑ i, ZMod.toRatAddCircle (d i) ((u₁ + u₂).2 i * v.1 i - (u₁ + u₂).1 i * v.2 i) =
        (∑ i, ZMod.toRatAddCircle (d i) (u₁.2 i * v.1 i - u₁.1 i * v.2 i)) +
          ∑ i, ZMod.toRatAddCircle (d i) (u₂.2 i * v.1 i - u₂.1 i * v.2 i)
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

@[simp]
theorem symplecticPairing_apply (d : ι → ℕ) (u v : AbelianPauli d) :
    symplecticPairing d u v =
      ∑ i : ι, ZMod.toRatAddCircle (d i) (u.2 i * v.1 i - u.1 i * v.2 i) := by rfl

theorem symplecticPairing_self (d : ι → ℕ) (u : AbelianPauli d) :
    symplecticPairing d u u = 0 := by
  rw [symplecticPairing_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm (u.2 i) (u.1 i), sub_self, map_zero]

theorem symplecticPairing_swap (d : ι → ℕ) (u v : AbelianPauli d) :
    symplecticPairing d v u = -symplecticPairing d u v := by
  rw [symplecticPairing_apply, symplecticPairing_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← map_neg]; congr 1; ring

theorem symplecticPairing_injective (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Function.Injective (symplecticPairing d) := by
  classical
  rw [injective_iff_map_eq_zero]; intro u hu
  have h2 : u.2 = 0 := funext fun j ↦ by
    have hj : symplecticPairing d u (Pi.single j 1, 0) = 0 := DFunLike.congr_fun hu _
    rw [symplecticPairing_apply, Finset.sum_eq_single j] at hj
    · simpa [ZMod.toRatAddCircle_eq_zero] using hj
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj'; exact (hj' (Finset.mem_univ j)).elim
  have h1 : u.1 = 0 := funext fun j ↦ by
    have hj : symplecticPairing d u (0, Pi.single j (-1)) = 0 := DFunLike.congr_fun hu _
    rw [symplecticPairing_apply, Finset.sum_eq_single j] at hj
    · simpa [ZMod.toRatAddCircle_eq_zero] using hj
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj'; exact (hj' (Finset.mem_univ j)).elim
  exact Prod.ext h1 h2

/-- Nondegeneracy: `symplecticPairing d` is bijective onto `CharacterModule (AbelianPauli d)`. -/
theorem symplecticPairing_bijective (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Function.Bijective (symplecticPairing d) := by
  classical
  let _ : Fintype (CharacterModule (AbelianPauli d)) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨symplecticPairing_injective d, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, TauCeti.natCard_characterModule]

end Symplectic

/-- Uniform-dimension `ZMod d₀`-valued symplectic pairing on `n` qudits of dimension `d₀`. -/
def uniformSymplecticForm (n d₀ : ℕ) (u v : AbelianPauli (fun _ : Fin n ↦ d₀)) : ZMod d₀ :=
  ∑ i : Fin n, (u.2 i * v.1 i - u.1 i * v.2 i)

theorem uniformSymplecticForm_def (n d₀ : ℕ) :
    uniformSymplecticForm n d₀ = fun u v ↦ ∑ i : Fin n, (u.2 i * v.1 i - u.1 i * v.2 i) := by rfl

@[simp]
theorem uniformSymplecticForm_apply (n d₀ : ℕ) (u v : AbelianPauli (fun _ : Fin n ↦ d₀)) :
    uniformSymplecticForm n d₀ u v = ∑ i : Fin n, (u.2 i * v.1 i - u.1 i * v.2 i) := by rfl

theorem symplecticPairing_uniform_eq (n d₀ : ℕ) (u v : AbelianPauli (fun _ : Fin n ↦ d₀)) :
    symplecticPairing (fun _ : Fin n ↦ d₀) u v =
      ZMod.toRatAddCircle d₀ (uniformSymplecticForm n d₀ u v) := by
  rw [symplecticPairing_apply, uniformSymplecticForm_apply, map_sum]

section PauliCommutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Commutation relation in `pauliGroup d` governed by `symplecticPairing d` and `pauliProj d`. -/
theorem pauliGroup_mul_comm (d : ι → ℕ) [∀ i, NeZero (d i)] (g₁ g₂ : pauliGroup d) :
    g₁.1.1 * g₂.1.1 = TauCeti.expCircle
      (symplecticPairing d (Multiplicative.toAdd (pauliProj d g₁))
        (Multiplicative.toAdd (pauliProj d g₂))) • (g₂.1.1 * g₁.1.1) := by
  obtain ⟨c₁, _, h₁⟩ := exists_circle_smul_multiWeyl_of_pauliProj d g₁
  obtain ⟨c₂, _, h₂⟩ := exists_circle_smul_multiWeyl_of_pauliProj d g₂
  rw [h₁, h₂, smul_mul_smul, smul_mul_smul, multiWeyl_mul_comm, ← symplecticPairing_apply,
    smul_smul, smul_smul]; congr 1; ring

theorem pauliGroup_commute_iff (d : ι → ℕ) [∀ i, NeZero (d i)] (g₁ g₂ : pauliGroup d) :
    Commute g₁ g₂ ↔ symplecticPairing d (Multiplicative.toAdd (pauliProj d g₁))
      (Multiplicative.toAdd (pauliProj d g₂)) = 0 := by
  rw [Commute, SemiconjBy, Subtype.ext_iff, Subtype.ext_iff]
  change g₁.1.1 * g₂.1.1 = g₂.1.1 * g₁.1.1 ↔ _; rw [pauliGroup_mul_comm]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, TauCeti.expCircle.map_zero_eq_one, one_smul]⟩
  have htr := congrArg (fun M ↦ ((g₂.1.1 * g₁.1.1)ᴴ * M).trace) h
  have hunit : (g₂.1.1 * g₁.1.1)ᴴ * (g₂.1.1 * g₁.1.1) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (g₂ * g₁).1.2
  simp only [Matrix.mul_smul, hunit, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  have hcard : (Fintype.card (QuditBasis d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact TauCeti.expCircle_eq_one_iff.mp (mul_right_cancel₀ hcard (by simpa using htr))

/-- The center of `pauliGroup d` equals the scalar kernel `(pauliProj d).ker`. -/
theorem center_pauliGroup_eq_ker_pauliProj (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Subgroup.center (pauliGroup d) = (pauliProj d).ker := by
  ext g; rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  refine ⟨fun hcenter ↦ ?_, fun hg h ↦ (pauliGroup_commute_iff d h g).mpr (by simp [hg])⟩
  have hzero : symplecticPairing d (Multiplicative.toAdd (pauliProj d g)) = 0 := by
    ext v; obtain ⟨h, hh⟩ := pauliProj_surjective d (Multiplicative.ofAdd v)
    change symplecticPairing d (Multiplicative.toAdd (pauliProj d g)) v = 0
    rw [← toAdd_ofAdd v, ← hh]
    exact (pauliGroup_commute_iff d g h).mp (hcenter h).symm
  exact Multiplicative.toAdd.injective
    ((map_eq_zero_iff (symplecticPairing d) (symplecticPairing_injective d)).mp hzero)

/-- Canonical isomorphism between `pauliGroup d` modulo its center and
`Multiplicative (AbelianPauli d)`. -/
noncomputable def pauliGroupQuotientCenterEquiv (d : ι → ℕ) [∀ i, NeZero (d i)] :
    pauliGroup d ⧸ Subgroup.center (pauliGroup d) ≃* Multiplicative (AbelianPauli d) :=
  (QuotientGroup.quotientMulEquivOfEq (center_pauliGroup_eq_ker_pauliProj d)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (pauliProj d) (pauliProj_surjective d))

theorem exists_not_commute_pauliGroup (d : ι → ℕ) [∀ i, NeZero (d i)] (hd : ∃ i : ι, 2 ≤ d i) :
    ∃ g₁ g₂ : pauliGroup d, ¬ Commute g₁ g₂ := by
  obtain ⟨i, hi⟩ := hd; let e_i : ∀ j : ι, ZMod (d j) := Pi.single i 1
  refine ⟨mkPauli d 1 (one_mem _) 0 e_i, mkPauli d 1 (one_mem _) e_i 0, ?_⟩
  rw [pauliGroup_commute_iff, pauliProj_mkPauli, pauliProj_mkPauli]
  change symplecticPairing d (0, e_i) (e_i, 0) ≠ 0
  rw [symplecticPairing_apply, Finset.sum_eq_single i]
  · simp only [e_i, Pi.zero_apply, Pi.single_eq_same, mul_one, zero_mul, sub_zero, ne_eq,
      ZMod.toRatAddCircle_eq_zero]
    exact (@ZMod.one_eq_zero_iff (d i)).not.mpr (by omega)
  · intro j _ hji; simp [e_i, Pi.single_eq_of_ne hji]
  · intro hi'; exact (hi' (Finset.mem_univ i)).elim

end PauliCommutation

/-! ### 4. Symplectic isotropic and Lagrangian subgroups -/

section SymplecticSubgroups

variable {ι : Type*} [Fintype ι]

/-- Symplectic orthogonal complement `{v | ∀ w ∈ W, symplecticPairing d w v = 0}` of `W`. -/
def symplecticOrthogonal (d : ι → ℕ) (W : AddSubgroup (AbelianPauli d)) :
    AddSubgroup (AbelianPauli d) where
  carrier := {v | ∀ w ∈ W, symplecticPairing d w v = 0}
  zero_mem' w _ := map_zero (symplecticPairing d w)
  add_mem' hv₁ hv₂ w hw := by rw [map_add, hv₁ w hw, hv₂ w hw, add_zero]
  neg_mem' hv w hw := by rw [map_neg, hv w hw, neg_zero]

@[simp]
theorem mem_symplecticOrthogonal_iff (d : ι → ℕ) (W : AddSubgroup (AbelianPauli d))
    {v : AbelianPauli d} :
    v ∈ symplecticOrthogonal d W ↔ ∀ w ∈ W, symplecticPairing d w v = 0 := by rfl

theorem symplecticOrthogonal_antitone (d : ι → ℕ) {W₁ W₂ : AddSubgroup (AbelianPauli d)}
    (h : W₁ ≤ W₂) : symplecticOrthogonal d W₂ ≤ symplecticOrthogonal d W₁ :=
  fun _ hv w hw ↦ hv w (h hw)

/-- `W ≤ AbelianPauli d` is isotropic when `symplecticPairing d` vanishes on `W × W`. -/
def IsSymplecticIsotropic (d : ι → ℕ) (W : AddSubgroup (AbelianPauli d)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, symplecticPairing d u v = 0

theorem isSymplecticIsotropic_def (d : ι → ℕ) (W : AddSubgroup (AbelianPauli d)) :
    IsSymplecticIsotropic d W ↔ ∀ u ∈ W, ∀ v ∈ W, symplecticPairing d u v = 0 := by rfl

theorem isSymplecticIsotropic_iff_le_symplecticOrthogonal (d : ι → ℕ)
    (W : AddSubgroup (AbelianPauli d)) :
    IsSymplecticIsotropic d W ↔ W ≤ symplecticOrthogonal d W := by
  rw [isSymplecticIsotropic_def]
  exact ⟨fun h _ hv w hw ↦ h w hw _ hv, fun h u hu _ hv ↦ h hv u hu⟩

/-- `W ≤ AbelianPauli d` is Lagrangian when `W = symplecticOrthogonal d W`. -/
def IsSymplecticLagrangian (d : ι → ℕ) (W : AddSubgroup (AbelianPauli d)) : Prop :=
  W = symplecticOrthogonal d W

theorem isSymplecticLagrangian_def (d : ι → ℕ) (W : AddSubgroup (AbelianPauli d)) :
    IsSymplecticLagrangian d W ↔ W = symplecticOrthogonal d W := by rfl

theorem IsSymplecticLagrangian.isSymplecticIsotropic {d : ι → ℕ}
    {W : AddSubgroup (AbelianPauli d)} (hW : IsSymplecticLagrangian d W) :
    IsSymplecticIsotropic d W :=
  (isSymplecticIsotropic_iff_le_symplecticOrthogonal d W).mpr (le_of_eq hW)

theorem natCard_abelianPauli (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Nat.card (AbelianPauli d) = (∏ i : ι, d i) ^ 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi, sq]; simp [ZMod.card]

/-- Symplectic orthogonal cardinality identity
`Nat.card W * Nat.card (symplecticOrthogonal d W) = (∏ i, d i) ^ 2`. -/
theorem natCard_mul_natCard_symplecticOrthogonal (d : ι → ℕ) [∀ i, NeZero (d i)]
    (W : AddSubgroup (AbelianPauli d)) :
    Nat.card W * Nat.card (symplecticOrthogonal d W) = (∏ i : ι, d i) ^ 2 := by
  let res := CharacterModule.dual W.subtype.toIntLinearMap
  let φ : AbelianPauli d →+ CharacterModule W := (-res.toAddMonoidHom).comp (symplecticPairing d)
  have hφ : ∀ (v : AbelianPauli d) (w : W), φ v w = symplecticPairing d w.1 v := fun v w ↦ by
    change -(symplecticPairing d v w.1) = _; rw [symplecticPairing_swap d w.1 v, neg_neg]
  have hker : φ.ker = symplecticOrthogonal d W := by
    ext v; rw [AddMonoidHom.mem_ker, CharacterModule.ext_iff, mem_symplecticOrthogonal_iff]
    change (∀ w : W, φ v w = 0) ↔ ∀ w ∈ W, symplecticPairing d w v = 0
    exact ⟨fun hv w hw ↦ (hφ v ⟨w, hw⟩).symm.trans (hv ⟨w, hw⟩),
      fun hv w ↦ (hφ v w).trans (hv w.1 w.2)⟩
  have hsurj : Function.Surjective φ := fun χ ↦ by
    obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective W.subtype.toIntLinearMap
      W.subtype_injective (-χ)
    obtain ⟨v, hv⟩ := (symplecticPairing_bijective d).2 ψ
    refine ⟨v, ?_⟩
    change -(CharacterModule.dual W.subtype.toIntLinearMap (symplecticPairing d v)) = χ
    rw [hv, hψ, neg_neg]
  have hquot : Nat.card (AbelianPauli d ⧸ symplecticOrthogonal d W) = Nat.card W := by
    rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      TauCeti.natCard_characterModule]
  have hind := AddSubgroup.index_mul_card (symplecticOrthogonal d W)
  rwa [AddSubgroup.index, hquot, natCard_abelianPauli] at hind

@[simp]
theorem symplecticOrthogonal_symplecticOrthogonal (d : ι → ℕ) [∀ i, NeZero (d i)]
    (W : AddSubgroup (AbelianPauli d)) :
    symplecticOrthogonal d (symplecticOrthogonal d W) = W := by
  have hle : W ≤ symplecticOrthogonal d (symplecticOrthogonal d W) := fun w hw v hv ↦ by
    rw [symplecticPairing_swap, hv w hw, neg_zero]
  have h1 := natCard_mul_natCard_symplecticOrthogonal d W
  have h2 := natCard_mul_natCard_symplecticOrthogonal d (symplecticOrthogonal d W)
  have heq : Nat.card (symplecticOrthogonal d W) *
      Nat.card (symplecticOrthogonal d (symplecticOrthogonal d W)) =
      Nat.card (symplecticOrthogonal d W) * Nat.card W := by rw [h2, ← h1, mul_comm]
  exact (AddSubgroup.eq_of_le_of_card_ge hle
    (le_of_eq (Nat.mul_left_cancel Nat.card_pos heq))).symm

theorem isSymplecticLagrangian_iff_card (d : ι → ℕ) [∀ i, NeZero (d i)]
    (W : AddSubgroup (AbelianPauli d)) :
    IsSymplecticLagrangian d W ↔ IsSymplecticIsotropic d W ∧ Nat.card W = ∏ i : ι, d i := by
  rw [isSymplecticLagrangian_def, isSymplecticIsotropic_iff_le_symplecticOrthogonal]
  refine ⟨fun hW ↦ ⟨le_of_eq hW, ?_⟩, fun ⟨hle, hcard⟩ ↦ ?_⟩
  · have hcard := natCard_mul_natCard_symplecticOrthogonal d W
    rw [← hW, ← sq] at hcard; exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hcard
  · have hmul := natCard_mul_natCard_symplecticOrthogonal d W
    rw [← hcard, sq] at hmul
    exact AddSubgroup.eq_of_le_of_card_ge hle (le_of_eq (Nat.mul_left_cancel Nat.card_pos hmul))

end SymplecticSubgroups

/-! ### 5. Stabilizer subgroups, code subspace, projector trace formula, lifting, and conjugacy -/

section StabilizerCodes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Concrete matrix stabilizer subgroup of `pauliGroup d`: abelian and phase-free. -/
def IsStabilizerSubgroup (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) : Prop :=
  (∀ g₁ ∈ S, ∀ g₂ ∈ S, Commute g₁ g₂) ∧ ∀ g ∈ S, g ∈ (pauliProj d).ker → g = 1

theorem isStabilizerSubgroup_def (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    IsStabilizerSubgroup d S ↔
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, Commute g₁ g₂) ∧ ∀ g ∈ S, g ∈ (pauliProj d).ker → g = 1 := by rfl

/-- Image of a subgroup `S ≤ pauliGroup d` in the additive phase space `AbelianPauli d`. -/
noncomputable def stabilizerAbelianSubgroup (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) : AddSubgroup (AbelianPauli d) :=
  Subgroup.toAddSubgroup' (S.map (pauliProj d))

theorem stabilizerAbelianSubgroup_def (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) :
    stabilizerAbelianSubgroup d S = Subgroup.toAddSubgroup' (S.map (pauliProj d)) := by rfl

@[simp]
theorem mem_stabilizerAbelianSubgroup_iff (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) {w : AbelianPauli d} :
    w ∈ stabilizerAbelianSubgroup d S ↔
      ∃ s ∈ S, Multiplicative.toAdd (pauliProj d s) = w := by
  rw [stabilizerAbelianSubgroup_def]
  change Multiplicative.ofAdd w ∈ S.map (pauliProj d) ↔ _; rw [Subgroup.mem_map]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← h]; rfl⟩

theorem IsStabilizerSubgroup.pauliProj_injOn {d : ι → ℕ} [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    Set.InjOn (pauliProj d) (S : Set (pauliGroup d)) := fun s₁ hs₁ s₂ hs₂ heq ↦
  mul_inv_eq_one.mp <| hS.2 (s₁ * s₂⁻¹) (mul_mem hs₁ (inv_mem hs₂)) <| by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]

theorem IsStabilizerSubgroup.isSymplecticIsotropic {d : ι → ℕ} [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    IsSymplecticIsotropic d (stabilizerAbelianSubgroup d S) := by
  intro u hu v hv
  obtain ⟨s₁, hs₁, rfl⟩ := (mem_stabilizerAbelianSubgroup_iff d S).mp hu
  obtain ⟨s₂, hs₂, rfl⟩ := (mem_stabilizerAbelianSubgroup_iff d S).mp hv
  exact (pauliGroup_commute_iff d s₁ s₂).mp (hS.1 s₁ hs₁ s₂ hs₂)

/-- Canonical multiplicative isomorphism `S ≃* Multiplicative (stabilizerAbelianSubgroup d S)`. -/
noncomputable def IsStabilizerSubgroup.mulEquivAbelian {d : ι → ℕ} [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    S ≃* Multiplicative (stabilizerAbelianSubgroup d S) :=
  (MonoidHom.ofInjective (f := (pauliProj d).comp S.subtype) fun s₁ s₂ h ↦
    Subtype.ext (IsStabilizerSubgroup.pauliProj_injOn hS s₁.2 s₂.2 h)).trans
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd x.1, by
        obtain ⟨s, hs⟩ := x.2
        exact (mem_stabilizerAbelianSubgroup_iff d S).mpr
          ⟨s.1, s.2, congrArg Multiplicative.toAdd hs⟩⟩
      invFun := fun y ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd y).1, by
        obtain ⟨s, hs, hsy⟩ :=
          (mem_stabilizerAbelianSubgroup_iff d S).mp (Multiplicative.toAdd y).2
        exact ⟨⟨s, hs⟩, Multiplicative.toAdd.injective hsy⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

@[simp]
theorem IsStabilizerSubgroup.coe_mulEquivAbelian_apply {d : ι → ℕ} [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) (s : S) :
    (Multiplicative.toAdd (IsStabilizerSubgroup.mulEquivAbelian hS s)).1 =
      Multiplicative.toAdd (pauliProj d s.1) := by rfl

theorem IsStabilizerSubgroup.nonempty_mulEquiv_stabilizerAbelianSubgroup {d : ι → ℕ}
    [∀ i, NeZero (d i)] {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    Nonempty (S ≃* Multiplicative (stabilizerAbelianSubgroup d S)) :=
  ⟨IsStabilizerSubgroup.mulEquivAbelian hS⟩

theorem IsStabilizerSubgroup.natCard_eq {d : ι → ℕ} [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    Nat.card S = Nat.card (stabilizerAbelianSubgroup d S) := by
  rw [Nat.card_congr (IsStabilizerSubgroup.mulEquivAbelian hS).toEquiv,
    Nat.card_congr Multiplicative.toAdd]

/-- Joint `+1` eigenspace `{ψ | ∀ s ∈ S, s.1.1.mulVec ψ = ψ}` of a Pauli subgroup `S`. -/
def codeSubspace (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    Submodule ℂ (QuditBasis d → ℂ) where
  carrier := {ψ | ∀ s ∈ S, s.1.1.mulVec ψ = ψ}
  zero_mem' s _ := Matrix.mulVec_zero s.1.1
  add_mem' {_ _} h₁ h₂ s hs := by rw [Matrix.mulVec_add, h₁ s hs, h₂ s hs]
  smul_mem' _ {_} h s hs := by rw [Matrix.mulVec_smul, h s hs]

@[simp]
theorem mem_codeSubspace_iff (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d))
    {ψ : QuditBasis d → ℂ} :
    ψ ∈ codeSubspace d S ↔ ∀ s ∈ S, s.1.1.mulVec ψ = ψ := by rfl

/-- Orthogonal projector `(Nat.card S)⁻¹ • ∑_{s ∈ S} s` onto `codeSubspace d S`. -/
noncomputable def codeProjector (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    Matrix (QuditBasis d) (QuditBasis d) ℂ := (Nat.card S : ℂ)⁻¹ • ∑ᶠ s : S, s.1.1.1

theorem codeProjector_def (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    codeProjector d S = (Nat.card S : ℂ)⁻¹ • ∑ᶠ s : S, s.1.1.1 := by rfl

theorem codeProjector_eq_sum (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d))
    [Fintype S] : codeProjector d S = (Nat.card S : ℂ)⁻¹ • ∑ s : S, s.1.1.1 := by
  rw [codeProjector_def, finsum_eq_sum_of_fintype]

private lemma mul_codeProjector_of_mem (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) {s₀ : pauliGroup d} (hs₀ : s₀ ∈ S) :
    s₀.1.1 * codeProjector d S = codeProjector d S := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [codeProjector_eq_sum, Matrix.mul_smul, Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨s₀, hs₀⟩ : S))
    (fun s : S ↦ s₀.1.1 * s.1.1.1) (fun t : S ↦ t.1.1.1) fun _ ↦ rfl

theorem codeProjector_mul_self (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    codeProjector d S * codeProjector d S = codeProjector d S := by
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  conv_lhs => arg 1; rw [codeProjector_eq_sum]
  rw [smul_mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl fun s _ ↦ mul_codeProjector_of_mem d S s.2, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

theorem codeProjector_isHermitian (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    (codeProjector d S).IsHermitian := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Matrix.IsHermitian, codeProjector_eq_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, show star ((Nat.card S : ℂ)⁻¹) = (Nat.card S : ℂ)⁻¹ by simp]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv S) (fun s : S ↦ (s.1.1.1)ᴴ) (fun t : S ↦ t.1.1.1) fun _ ↦ rfl

theorem mem_codeSubspace_iff_codeProjector_mulVec (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) {ψ : QuditBasis d → ℂ} :
    ψ ∈ codeSubspace d S ↔ (codeProjector d S).mulVec ψ = ψ := by
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  refine ⟨fun hψ ↦ ?_, fun hproj s hs ↦ ?_⟩
  · rw [codeProjector_eq_sum, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Finset.sum_congr rfl fun s _ ↦ (mem_codeSubspace_iff d S).mp hψ s.1 s.2, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  · rw [← hproj, Matrix.mulVec_mulVec, mul_codeProjector_of_mem d S hs]

theorem range_toLin'_codeProjector (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) :
    LinearMap.range (Matrix.toLin' (codeProjector d S)) = codeSubspace d S := by
  ext ψ; rw [LinearMap.mem_range, mem_codeSubspace_iff_codeProjector_mulVec]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun hψ ↦ ⟨ψ, hψ⟩⟩
  rw [← hφ, Matrix.toLin'_apply, Matrix.mulVec_mulVec, codeProjector_mul_self]

/-- Trace of `codeProjector d S` for a stabilizer subgroup `S`: `(∏ i, d i) / Nat.card S`. -/
theorem trace_codeProjector (d : ι → ℕ) [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    (codeProjector d S).trace = ((∏ i : ι, d i : ℕ) : ℂ) / (Nat.card S : ℂ) := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [codeProjector_eq_sum, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (1 : S)]
  · have hone : ((1 : S).1.1.1).trace = ((∏ i : ι, d i : ℕ) : ℂ) := by
      change (1 : Matrix (QuditBasis d) (QuditBasis d) ℂ).trace = _
      rw [Matrix.trace_one, Fintype.card_pi]; simp [ZMod.card]
    rw [hone, smul_eq_mul, div_eq_inv_mul]
  · intro s _ hs1
    exact trace_eq_zero_of_notMem_ker_pauliProj d fun hk ↦ hs1 (Subtype.ext (hS.2 s.1 s.2 hk))
  · intro h1; exact (h1 (Finset.mem_univ _)).elim

theorem natCard_mul_finrank_codeSubspace (d : ι → ℕ) [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    Nat.card S * Module.finrank ℂ (codeSubspace d S) = ∏ i : ι, d i := by
  let f := Matrix.toLin' (codeProjector d S)
  have hidem : IsIdempotentElem f := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, codeProjector_mul_self]
  have hproj : LinearMap.IsProj (codeSubspace d S) f :=
    range_toLin'_codeProjector d S ▸ (LinearMap.isProj_range_iff_isIdempotentElem f).mpr hidem
  have htr := hproj.trace; rw [Matrix.trace_toLin'_eq, trace_codeProjector d hS] at htr
  have hcard : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
  exact Nat.cast_injective (R := ℂ) (by rw [Nat.cast_mul, ← htr, mul_div_cancel₀ _ hcard])

/-- Dimension of `codeSubspace d S` for a stabilizer subgroup `S`. -/
theorem finrank_codeSubspace (d : ι → ℕ) [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hS : IsStabilizerSubgroup d S) :
    Module.finrank ℂ (codeSubspace d S) = (∏ i : ι, d i) / Nat.card S := by
  rw [← natCard_mul_finrank_codeSubspace d hS, mul_comm, Nat.mul_div_cancel _ Nat.card_pos]

/-- Self-dual stabilizer subgroup: a stabilizer subgroup with `1`-dimensional code subspace. -/
def IsSelfDualStabilizer (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) : Prop :=
  IsStabilizerSubgroup d S ∧ Module.finrank ℂ (codeSubspace d S) = 1

theorem isSelfDualStabilizer_def (d : ι → ℕ) [∀ i, NeZero (d i)] (S : Subgroup (pauliGroup d)) :
    IsSelfDualStabilizer d S ↔
      IsStabilizerSubgroup d S ∧ Module.finrank ℂ (codeSubspace d S) = 1 := by rfl

theorem isSelfDualStabilizer_iff_card (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) :
    IsSelfDualStabilizer d S ↔ IsStabilizerSubgroup d S ∧ Nat.card S = ∏ i : ι, d i := by
  rw [isSelfDualStabilizer_def]; refine and_congr_right fun hS ↦ ?_
  have hmul := natCard_mul_finrank_codeSubspace d hS
  have hpos : 0 < ∏ i : ι, d i := Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (NeZero.ne (d i))
  exact ⟨fun hrk ↦ by rw [hrk, mul_one] at hmul; exact hmul,
    fun hc ↦ Nat.mul_left_cancel hpos ((hc ▸ hmul).trans (mul_one _).symm)⟩

theorem isSelfDualStabilizer_iff_isSymplecticLagrangian (d : ι → ℕ) [∀ i, NeZero (d i)]
    (S : Subgroup (pauliGroup d)) :
    IsSelfDualStabilizer d S ↔
      IsStabilizerSubgroup d S ∧ IsSymplecticLagrangian d (stabilizerAbelianSubgroup d S) := by
  rw [isSelfDualStabilizer_iff_card]; refine and_congr_right fun hS ↦ ?_
  rw [isSymplecticLagrangian_iff_card, IsStabilizerSubgroup.natCard_eq hS]
  exact ⟨fun hc ↦ ⟨IsStabilizerSubgroup.isSymplecticIsotropic hS, hc⟩, fun h ↦ h.2⟩

/-- Error-detection theorem for self-dual stabilizer codes. -/
theorem selfDualStabilizer_detects_error {d : ι → ℕ} [∀ i, NeZero (d i)]
    {S : Subgroup (pauliGroup d)} (hSD : IsSelfDualStabilizer d S) {g : pauliGroup d}
    (hg : Multiplicative.toAdd (pauliProj d g) ∉ stabilizerAbelianSubgroup d S)
    {ψ : QuditBasis d → ℂ} (hψ : ψ ∈ codeSubspace d S) (hψ0 : ψ ≠ 0) :
    (∃ s ∈ S, s.1.1.mulVec (g.1.1.mulVec ψ) ≠ g.1.1.mulVec ψ) ∧
      g.1.1.mulVec ψ ∉ codeSubspace d S := by
  have hLag := ((isSelfDualStabilizer_iff_isSymplecticLagrangian d S).mp hSD).2
  have hnotOrth : Multiplicative.toAdd (pauliProj d g) ∉
      symplecticOrthogonal d (stabilizerAbelianSubgroup d S) := hLag ▸ hg
  rw [mem_symplecticOrthogonal_iff] at hnotOrth; push Not at hnotOrth
  obtain ⟨w, hw, hpair⟩ := hnotOrth
  obtain ⟨s, hs, rfl⟩ := (mem_stabilizerAbelianSubgroup_iff d S).mp hw
  have hexp_ne : TauCeti.expCircle (symplecticPairing d (Multiplicative.toAdd (pauliProj d s))
      (Multiplicative.toAdd (pauliProj d g))) ≠ 1 := mt TauCeti.expCircle_eq_one_iff.mp hpair
  have hne : s.1.1.mulVec (g.1.1.mulVec ψ) ≠ g.1.1.mulVec ψ := fun heq ↦ by
    rw [Matrix.mulVec_mulVec, pauliGroup_mul_comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      (mem_codeSubspace_iff d S).mp hψ s hs] at heq
    have hsub : (TauCeti.expCircle (symplecticPairing d (Multiplicative.toAdd (pauliProj d s))
        (Multiplicative.toAdd (pauliProj d g))) - 1) • g.1.1.mulVec ψ = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    have hgψ := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hexp_ne)
    have hinv : (g⁻¹).1.1 * g.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp g.1.2
    exact hψ0 (by rw [← Matrix.one_mulVec ψ, ← hinv, ← Matrix.mulVec_mulVec, hgψ,
      Matrix.mulVec_zero])
  exact ⟨⟨s, hs, hne⟩, fun hmem ↦ hne ((mem_codeSubspace_iff d S).mp hmem s hs)⟩

private lemma weylHeisenberg_pow {d₀ : ℕ} [NeZero d₀] (u v : ZMod d₀) (k : ℕ) :
    Matrix.weylHeisenberg u v ^ k =
      WeylHeisenberg.rootOfUnity (((k * (k - 1) / 2 : ℕ) : ZMod d₀) * (u * v)) •
        Matrix.weylHeisenberg (k • u) (k • v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, Matrix.weylHeisenberg_mul, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add, succ_nsmul, succ_nsmul]; congr 2
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [Nat.add_sub_cancel, htri, nsmul_eq_mul]; push_cast; ring

private lemma exists_singleSite_phase_pow_eq_one {d₀ : ℕ} [NeZero d₀] (u v : ZMod d₀)
    {r : ℕ} (hu : r • u = 0) (hv : r • v = 0) :
    ∃ c : Circle, (∃ k : ℕ, c = pauliHalfRootCircle d₀ ^ k) ∧
      ((c : ℂ) • Matrix.weylHeisenberg u v) ^ r = 1 := by
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨s, hs⟩
  · have htri : (m + m) * (m + m - 1) / 2 = m * (m + m - 1) := by
      rw [show m + m = 2 * m by ring, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
    rcases Nat.even_or_odd d₀ with hd_even | ⟨t, ht⟩
    · let y : ZMod (pauliPhaseOrder d₀) :=
        -(((m + m - 1) * u.val * v.val : ℕ) : ZMod (pauliPhaseOrder d₀))
      refine ⟨pauliHalfRootCircle d₀ ^ y.val, ⟨y.val, rfl⟩, ?_⟩
      rw [smul_pow, weylHeisenberg_pow, hu, hv, Matrix.weylHeisenberg_zero_zero, smul_smul,
        mul_comm _ (WeylHeisenberg.rootOfUnity _), htri, Circle.coe_pow, coe_pauliHalfRootCircle]
      have hy : pauliHalfRoot d₀ ^ y.val = WeylHeisenberg.rootOfUnity y := by
        rw [pauliHalfRoot_def, WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]
      have hcast : (((m * (m + m - 1) : ℕ) : ZMod d₀) * (u * v)) =
          ((m * (m + m - 1) * u.val * v.val : ℕ) : ZMod d₀) := by push_cast; simp [mul_assoc]
      have htheta : WeylHeisenberg.rootOfUnity (((m * (m + m - 1) : ℕ) : ZMod d₀) * (u * v)) =
          WeylHeisenberg.rootOfUnity
            ((((m + m) * ((m + m - 1) * u.val * v.val) : ℕ) : ZMod (pauliPhaseOrder d₀))) := by
        rw [hcast, rootOfUnity_eq_expCircle, rootOfUnity_eq_expCircle,
          ZMod.toRatAddCircle_natCast, ZMod.toRatAddCircle_natCast,
          pauliPhaseOrder_of_even hd_even]
        congr 2; have hd0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
        push_cast; field_simp [hd0]; ring
      rw [hy, WeylHeisenberg.rootOfUnity_pow, htheta, ← WeylHeisenberg.rootOfUnity_add,
        show (((m + m) * ((m + m - 1) * u.val * v.val) : ℕ) : ZMod (pauliPhaseOrder d₀)) +
          ((m + m : ℕ) : ZMod (pauliPhaseOrder d₀)) * y = 0 by simp only [y]; push_cast; ring,
        WeylHeisenberg.rootOfUnity_zero, one_smul]
    · let inv2 : ZMod d₀ := ((t + 1 : ℕ) : ZMod d₀)
      have hinv2 : (2 : ZMod d₀) * inv2 = 1 := by
        have h2t : ((2 * (t + 1) : ℕ) : ZMod d₀) = ((d₀ + 1 : ℕ) : ZMod d₀) := by congr 1; omega
        simpa [inv2, Nat.cast_mul, CharP.cast_eq_zero] using h2t
      let x : ZMod d₀ := -(inv2 * ((m + m - 1 : ℕ) : ZMod d₀) * (u * v))
      refine ⟨pauliHalfRootCircle d₀ ^ x.val, ⟨x.val, rfl⟩, ?_⟩
      rw [smul_pow, weylHeisenberg_pow, hu, hv, Matrix.weylHeisenberg_zero_zero, smul_smul, htri,
        Circle.coe_pow, coe_pauliHalfRootCircle, pauliHalfRoot_of_odd ⟨t, ht⟩,
        WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val,
        WeylHeisenberg.rootOfUnity_pow, ← WeylHeisenberg.rootOfUnity_add]
      have hzero : ((m + m : ℕ) : ZMod d₀) * x +
          ((m * (m + m - 1) : ℕ) : ZMod d₀) * (u * v) = 0 := by
        calc ((m + m : ℕ) : ZMod d₀) * x + ((m * (m + m - 1) : ℕ) : ZMod d₀) * (u * v)
            = (1 - (2 : ZMod d₀) * inv2) *
                ((m : ZMod d₀) * ((m + m - 1 : ℕ) : ZMod d₀) * (u * v)) := by
              simp only [x]; push_cast; ring
          _ = 0 := by rw [hinv2, sub_self, zero_mul]
      rw [hzero, WeylHeisenberg.rootOfUnity_zero, one_smul]
  · refine ⟨1, ⟨0, by simp⟩, ?_⟩
    rw [Circle.coe_one, one_smul, weylHeisenberg_pow, hu, hv, Matrix.weylHeisenberg_zero_zero]
    have htri : r * (r - 1) / 2 = r * s := by
      rw [show r - 1 = 2 * s by omega, show r * (2 * s) = 2 * (r * s) by ring,
        Nat.mul_div_right _ (by decide : 0 < 2)]
    have hzero : ((r * (r - 1) / 2 : ℕ) : ZMod d₀) * (u * v) = 0 := by
      rw [htri, Nat.cast_mul, show (r : ZMod d₀) * (s : ZMod d₀) * (u * v) =
        (s : ZMod d₀) * ((r • u) * v) by simp [nsmul_eq_mul]; ring, hu, zero_mul, mul_zero]
    rw [hzero, WeylHeisenberg.rootOfUnity_zero, one_smul]

private lemma exists_pauli_lift_pow_eq_one (d : ι → ℕ) [∀ i, NeZero (d i)]
    (w : AbelianPauli d) {r : ℕ} (hw : r • w = 0) :
    ∃ g : pauliGroup d, g ^ r = 1 ∧ Multiplicative.toAdd (pauliProj d g) = w := by
  have hsite : ∀ i : ι, ∃ c ∈ pauliScalarSubgroup d,
      ((c : ℂ) • Matrix.weylHeisenberg (w.1 i) (w.2 i)) ^ r = 1 := fun i ↦ by
    obtain ⟨c, ⟨k, rfl⟩, hc⟩ := exists_singleSite_phase_pow_eq_one (w.1 i) (w.2 i)
      (congrFun (Prod.ext_iff.mp hw).1 i) (congrFun (Prod.ext_iff.mp hw).2 i)
    exact ⟨_, pow_mem (pauliHalfRootCircle_mem_pauliScalarSubgroup d i) k, hc⟩
  choose c hc hpow using hsite
  refine ⟨mkPauli d (∏ i, c i) (prod_mem fun i _ ↦ hc i) w.1 w.2, ?_, by simp⟩
  apply Subtype.ext; apply Subtype.ext
  change (((∏ i, c i : Circle) : ℂ) • multiWeyl d w.1 w.2) ^ r = 1
  have hpow_pi : ∀ k : ℕ,
      (Matrix.piKronecker fun i ↦ (c i : ℂ) • Matrix.weylHeisenberg (w.1 i) (w.2 i)) ^ k =
        Matrix.piKronecker fun i ↦ ((c i : ℂ) • Matrix.weylHeisenberg (w.1 i) (w.2 i)) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp_rw [pow_succ]; rw [ih, Matrix.piKronecker_mul]
  rw [coe_circle_prod, multiWeyl_def, ← piKronecker_smul, hpow_pi]
  simp_rw [hpow]; exact Matrix.piKronecker_one

private lemma commute_of_mem_closure {G : Type*} [Group G] {T : Set G}
    (hT : ∀ x ∈ T, ∀ y ∈ T, Commute x y) {a b : G}
    (ha : a ∈ Subgroup.closure T) (hb : b ∈ Subgroup.closure T) : Commute a b :=
  Subgroup.closure_induction
    (fun x hx ↦ Subgroup.closure_induction (fun y hy ↦ hT x hx y hy) (Commute.one_right x)
      (fun _ _ _ _ ↦ Commute.mul_right) (fun _ _ ↦ Commute.inv_right) hb)
    (Commute.one_left b) (fun _ _ _ _ ↦ Commute.mul_left) (fun _ _ ↦ Commute.inv_left) ha

/-- Lifting theorem: every symplectic isotropic subgroup `W ≤ AbelianPauli d` lifts to a
stabilizer subgroup `S ≤ pauliGroup d` with `stabilizerAbelianSubgroup d S = W`. -/
theorem exists_stabilizerSubgroup_lift (d : ι → ℕ) [∀ i, NeZero (d i)]
    (W : AddSubgroup (AbelianPauli d)) (hW : IsSymplecticIsotropic d W) :
    ∃ S : Subgroup (pauliGroup d),
      IsStabilizerSubgroup d S ∧ stabilizerAbelianSubgroup d S = W := by
  classical
  obtain ⟨κ, _, n, hn, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' W
  let _ : ∀ k : κ, NeZero (n k) := fun k ↦ ⟨by have := hn k; omega⟩
  let e : (∀ k : κ, ZMod (n k)) ≃+ W :=
    (DFinsupp.linearEquivFunOnFintype (R := ℤ) :
      (DirectSum κ fun k ↦ ZMod (n k)) ≃ₗ[ℤ] ∀ k : κ, ZMod (n k)).symm.toAddEquiv.trans e₀.symm
  have hgen : ∀ k : κ, ∃ g : pauliGroup d,
      g ^ n k = 1 ∧ Multiplicative.toAdd (pauliProj d g) = (e (Pi.single k 1)).1 := fun k ↦ by
    refine exists_pauli_lift_pow_eq_one d (e (Pi.single k 1)).1 ?_
    change ((n k • e (Pi.single k 1) : W)).1 = 0; rw [← map_nsmul]
    have hnk : n k • (Pi.single k 1 : ∀ j : κ, ZMod (n j)) = 0 := funext fun j ↦ by
      by_cases hj : j = k; · { subst hj; simp }; · simp [Pi.single_eq_of_ne hj]
    rw [hnk, map_zero, AddSubgroup.coe_zero]
  choose g hg_pow hg_proj using hgen
  have hg_comm : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, Commute x y := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    rw [pauliGroup_commute_iff, hg_proj, hg_proj]; exact hW _ (e _).2 _ (e _).2
  let C := Subgroup.closure (Set.range g)
  let _ : CommGroup C :=
    { (inferInstance : Group C) with
      mul_comm := fun a b ↦ Subtype.ext (commute_of_mem_closure hg_comm a.2 b.2) }
  let gC : ∀ k : κ, C := fun k ↦ ⟨g k, Subgroup.subset_closure ⟨k, rfl⟩⟩
  have hgC_pow : ∀ k : κ, gC k ^ n k = 1 := fun k ↦ Subtype.ext (hg_pow k)
  let ΦC : Multiplicative (∀ k : κ, ZMod (n k)) →* C :=
    { toFun := fun f ↦ ∏ k : κ, gC k ^ (Multiplicative.toAdd f k).val
      map_one' := by simp
      map_mul' := fun f₁ f₂ ↦ by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← pow_add]
        have hdiv := Nat.mod_add_div
          ((Multiplicative.toAdd f₁ k).val + (Multiplicative.toAdd f₂ k).val) (n k)
        have hval : (Multiplicative.toAdd (f₁ * f₂) k).val =
            ((Multiplicative.toAdd f₁ k).val + (Multiplicative.toAdd f₂ k).val) % n k :=
          ZMod.val_add _ _
        rw [← hdiv, ← hval, pow_add, pow_mul, hgC_pow k, one_pow, mul_one] }
  let Φ : Multiplicative (∀ k : κ, ZMod (n k)) →* pauliGroup d := C.subtype.comp ΦC
  have hΦ_proj : ∀ f : ∀ k : κ, ZMod (n k),
      Multiplicative.toAdd (pauliProj d (Φ (Multiplicative.ofAdd f))) = (e f).1 := fun f ↦ by
    have hprod : pauliProj d (Φ (Multiplicative.ofAdd f)) =
        ∏ k : κ, pauliProj d (g k) ^ (f k).val := by
      change (pauliProj d).comp C.subtype (∏ k : κ, gC k ^ (f k).val) = _
      rw [map_prod]; simp only [MonoidHom.comp_apply, map_pow]; rfl
    have htoAdd : ∀ (s : Finset κ) (F : κ → Multiplicative (AbelianPauli d)),
        Multiplicative.toAdd (∏ k ∈ s, F k) = ∑ k ∈ s, Multiplicative.toAdd (F k) := fun s F ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert k s hks ih => rw [Finset.prod_insert hks, toAdd_mul, Finset.sum_insert hks, ih]
    rw [hprod, htoAdd]
    have hterms : ∑ k : κ, Multiplicative.toAdd (pauliProj d (g k) ^ (f k).val) =
        ∑ k : κ, W.subtype ((f k).val • e (Pi.single k 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [toAdd_pow, hg_proj]; rfl
    rw [hterms, ← map_sum W.subtype]
    simp_rw [← map_nsmul]; rw [← map_sum]
    change (e (∑ k, (f k).val • Pi.single k 1)).1 = (e f).1
    congr 2; funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  refine ⟨Φ.range, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; change Φ x * Φ y = Φ y * Φ x
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨x, rfl⟩ hker
    have hf0 : (e (Multiplicative.toAdd x)).1 = (e 0).1 := by
      rw [← hΦ_proj (Multiplicative.toAdd x), ofAdd_toAdd, MonoidHom.mem_ker.mp hker, map_zero]
      rfl
    have hx1 : x = 1 := Multiplicative.toAdd.injective (e.injective (Subtype.ext hf0))
    rw [hx1, map_one]
  · ext w; rw [mem_stabilizerAbelianSubgroup_iff]
    exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [← ofAdd_toAdd x, hΦ_proj]; exact (e _).2,
      fun hw ↦ ⟨Φ (Multiplicative.ofAdd (e.symm ⟨w, hw⟩)), ⟨_, rfl⟩,
        by rw [hΦ_proj, e.apply_symm_apply]⟩⟩

/-- Pauli-conjugacy theorem: any two concrete stabilizer subgroups `S₁, S₂ ≤ pauliGroup d`
with the same abelianized subgroup are conjugate in `pauliGroup d`. -/
theorem exists_pauli_conj_of_stabilizerAbelianSubgroup_eq (d : ι → ℕ) [∀ i, NeZero (d i)]
    {S₁ S₂ : Subgroup (pauliGroup d)}
    (hS₁ : IsStabilizerSubgroup d S₁) (hS₂ : IsStabilizerSubgroup d S₂)
    (hW : stabilizerAbelianSubgroup d S₁ = stabilizerAbelianSubgroup d S₂) :
    ∃ p : pauliGroup d, S₁.map (MulAut.conj p) = S₂ := by
  let W := stabilizerAbelianSubgroup d S₁
  let eqvW : Multiplicative W ≃* Multiplicative (stabilizerAbelianSubgroup d S₂) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨(Multiplicative.toAdd x).1,
        by rw [← hW]; exact (Multiplicative.toAdd x).2⟩
      invFun := fun x ↦ Multiplicative.ofAdd ⟨(Multiplicative.toAdd x).1, by
        change (Multiplicative.toAdd x).1 ∈ stabilizerAbelianSubgroup d S₁
        rw [hW]; exact (Multiplicative.toAdd x).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let e₁ : Multiplicative W ≃* S₁ := (IsStabilizerSubgroup.mulEquivAbelian hS₁).symm
  let e₂ : Multiplicative W ≃* S₂ := eqvW.trans (IsStabilizerSubgroup.mulEquivAbelian hS₂).symm
  let s₁ : Multiplicative W →* pauliGroup d := S₁.subtype.comp e₁.toMonoidHom
  let s₂ : Multiplicative W →* pauliGroup d := S₂.subtype.comp e₂.toMonoidHom
  have hs₁_proj : ∀ w : W,
      Multiplicative.toAdd (pauliProj d (s₁ (Multiplicative.ofAdd w))) = w.1 := fun w ↦ by
    have h := congrArg (fun z : Multiplicative W ↦ (Multiplicative.toAdd z).1)
      ((IsStabilizerSubgroup.mulEquivAbelian hS₁).apply_symm_apply (Multiplicative.ofAdd w))
    rwa [IsStabilizerSubgroup.coe_mulEquivAbelian_apply] at h
  have hs₂_proj : ∀ w : W,
      Multiplicative.toAdd (pauliProj d (s₂ (Multiplicative.ofAdd w))) = w.1 := fun w ↦ by
    have h := congrArg
      (fun z : Multiplicative (stabilizerAbelianSubgroup d S₂) ↦ (Multiplicative.toAdd z).1)
      ((IsStabilizerSubgroup.mulEquivAbelian hS₂).apply_symm_apply
        (eqvW (Multiplicative.ofAdd w)))
    rwa [IsStabilizerSubgroup.coe_mulEquivAbelian_apply] at h
  have hdiff : ∀ w : W, ∃ c : ℂ,
      (s₂ (Multiplicative.ofAdd w)).1.1 = c • (s₁ (Multiplicative.ofAdd w)).1.1 := fun w ↦ by
    have hker : s₂ (Multiplicative.ofAdd w) * (s₁ (Multiplicative.ofAdd w))⁻¹ ∈
        (pauliProj d).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact Multiplicative.toAdd.injective ((hs₂_proj w).trans (hs₁_proj w).symm)
    obtain ⟨c, _, hc⟩ := (mem_ker_pauliProj_iff d _).mp hker; refine ⟨(c : ℂ), ?_⟩
    have hmul := congrArg (· * (s₁ (Multiplicative.ofAdd w)).1.1) hc
    have hinv : ((s₁ (Multiplicative.ofAdd w))⁻¹).1.1 * (s₁ (Multiplicative.ofAdd w)).1.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (s₁ (Multiplicative.ofAdd w)).1.2
    change (s₂ (Multiplicative.ofAdd w)).1.1 * ((s₁ (Multiplicative.ofAdd w))⁻¹).1.1 *
      (s₁ (Multiplicative.ofAdd w)).1.1 =
        ((c : ℂ) • 1) * (s₁ (Multiplicative.ofAdd w)).1.1 at hmul
    rwa [mul_assoc, hinv, mul_one, smul_mul_assoc, one_mul] at hmul
  choose χ hχ using hdiff
  have hχ_eq : ∀ (w : W) (z : ℂ),
      (s₂ (Multiplicative.ofAdd w)).1.1 = z • (s₁ (Multiplicative.ofAdd w)).1.1 → z = χ w :=
    fun w z hz ↦ by
      have hunit : ((s₁ (Multiplicative.ofAdd w)).1.1)ᴴ * (s₁ (Multiplicative.ofAdd w)).1.1 = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (s₁ (Multiplicative.ofAdd w)).1.2
      have htr := congrArg (fun M ↦ (((s₁ (Multiplicative.ofAdd w)).1.1)ᴴ * M).trace)
        (hz.symm.trans (hχ w))
      simp only [Matrix.mul_smul, hunit, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr
  let charW : AddChar W ℂ :=
    { toFun := χ
      map_zero_eq_one' := (hχ_eq 0 1 (by simp [ofAdd_zero])).symm
      map_add_eq_mul' := fun w₁ w₂ ↦ (hχ_eq (w₁ + w₂) (χ w₁ * χ w₂) (by
        rw [ofAdd_add, map_mul, map_mul]
        change (s₂ (Multiplicative.ofAdd w₁)).1.1 * (s₂ (Multiplicative.ofAdd w₂)).1.1 =
          (χ w₁ * χ w₂) •
            ((s₁ (Multiplicative.ofAdd w₁)).1.1 * (s₁ (Multiplicative.ofAdd w₂)).1.1)
        rw [hχ w₁, hχ w₂, smul_mul_smul])).symm }
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype (CharacterModule W) := Fintype.ofFinite (CharacterModule W)
  have hexp_bij : Function.Bijective
      (fun ψ : CharacterModule W ↦ TauCeti.expCircle.compAddMonoidHom ψ) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨TauCeti.expCircle.compAddMonoidHom_injective_right
      (AddChar.injective_iff.2 fun _ hx ↦ TauCeti.expCircle_eq_one_iff.mp hx), ?_⟩
    rw [AddChar.card_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      TauCeti.natCard_characterModule]
  obtain ⟨ψ₀, hψ₀⟩ := hexp_bij.2 charW
  obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective W.subtype.toIntLinearMap
    W.subtype_injective ψ₀
  obtain ⟨u, hu⟩ := (symplecticPairing_bijective d).2 ψ
  let p : pauliGroup d := mkPauli d 1 (one_mem _) u.1 u.2
  have hpinv : p.1.1 * (p⁻¹).1.1 = 1 :=
    congrArg Subtype.val (congrArg Subtype.val (mul_inv_cancel p))
  have hconj : ∀ w : W, MulAut.conj p (s₁ (Multiplicative.ofAdd w)) =
      s₂ (Multiplicative.ofAdd w) := fun w ↦ by
    apply Subtype.ext; apply Subtype.ext
    change p.1.1 * (s₁ (Multiplicative.ofAdd w)).1.1 * (p⁻¹).1.1 =
      (s₂ (Multiplicative.ofAdd w)).1.1
    have hψw : ψ w.1 = ψ₀ w := DFunLike.congr_fun hψ w
    have hexpw : TauCeti.expCircle (ψ₀ w) = χ w := DFunLike.congr_fun hψ₀ w
    rw [pauliGroup_mul_comm d p (s₁ (Multiplicative.ofAdd w)), smul_mul_assoc, mul_assoc, hpinv,
      mul_one, pauliProj_mkPauli, toAdd_ofAdd, hs₁_proj w, hu, hψw, hexpw, ← hχ w]
  refine ⟨p, ?_⟩; ext x; rw [Subgroup.mem_map]; constructor
  · rintro ⟨y, hy, rfl⟩
    let w := Multiplicative.toAdd (e₁.symm ⟨y, hy⟩)
    have hy_eq : y = s₁ (Multiplicative.ofAdd w) := by
      change y = (e₁ (Multiplicative.ofAdd w)).1; simp [w]
    rw [hy_eq]; change MulAut.conj p (s₁ (Multiplicative.ofAdd w)) ∈ S₂
    rw [hconj w]; exact (e₂ (Multiplicative.ofAdd w)).2
  · intro hx
    let w := Multiplicative.toAdd (e₂.symm ⟨x, hx⟩)
    have hx_eq : x = s₂ (Multiplicative.ofAdd w) := by
      change x = (e₂ (Multiplicative.ofAdd w)).1; simp [w]
    refine ⟨s₁ (Multiplicative.ofAdd w), (e₁ (Multiplicative.ofAdd w)).2, ?_⟩
    change MulAut.conj p (s₁ (Multiplicative.ofAdd w)) = x; rw [hconj w, ← hx_eq]

end StabilizerCodes

/-! ### 6. The self-dual stabilizer code graph -/

section CodeGraph

variable {ι : Type*} [Fintype ι]

/-- Code graph on self-dual (Lagrangian) stabilizer codes: distinct Lagrangian subgroups of
`AbelianPauli d` are adjacent when `1 < Nat.card ↥(W₁ ⊓ W₂)`. -/
def codeGraph (d : ι → ℕ) :
    SimpleGraph {W : AddSubgroup (AbelianPauli d) // IsSymplecticLagrangian d W} where
  Adj W₁ W₂ := W₁ ≠ W₂ ∧ 1 < Nat.card ↥(W₁.1 ⊓ W₂.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem codeGraph_def (d : ι → ℕ) :
    codeGraph d =
      { Adj := fun W₁ W₂ ↦ W₁ ≠ W₂ ∧ 1 < Nat.card ↥(W₁.1 ⊓ W₂.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp]
theorem codeGraph_adj (d : ι → ℕ)
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticLagrangian d W}) :
    (codeGraph d).Adj W₁ W₂ ↔ W₁ ≠ W₂ ∧ 1 < Nat.card ↥(W₁.1 ⊓ W₂.1) := by rfl

/-- Subgroup intersection label `W₁.1 ⊓ W₂.1` attached to an edge of `codeGraph d`. -/
def codeEdgeLabel {d : ι → ℕ}
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticLagrangian d W}) :
    AddSubgroup (AbelianPauli d) := W₁.1 ⊓ W₂.1

theorem codeEdgeLabel_def (d : ι → ℕ) :
    codeEdgeLabel (d := d) = fun W₁ W₂ ↦ W₁.1 ⊓ W₂.1 := by rfl

@[simp]
theorem codeEdgeLabel_apply {d : ι → ℕ}
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticLagrangian d W}) :
    codeEdgeLabel W₁ W₂ = W₁.1 ⊓ W₂.1 := by rfl

theorem codeEdgeLabel_symm {d : ι → ℕ}
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticLagrangian d W}) :
    codeEdgeLabel W₁ W₂ = codeEdgeLabel W₂ W₁ := inf_comm _ _

end CodeGraph

end Papers.arxiv_2311_13680
