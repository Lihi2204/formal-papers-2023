module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Rayomand P. Gundevia,
   Ramakanth Munipalli, Karen E. Willcox, "Domain decomposition for data-driven reduced modeling
   of large-scale systems", arXiv:2311.00883 (v1), https://arxiv.org/abs/2311.00883v1, DOI:
   https://doi.org/10.2514/1.J063715. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Full-Domain Solution Reconstruction and Overlapping Partitions of Unity

This module formalizes the full-domain solution reconstruction procedure from domain-decomposed
reduced solutions under standard Lean axioms, including subdomain initial-condition projection,
reduced-state lifting, zero-padded extension to global coordinates, Hadamard-weighted assembly,
the three-subdomain piecewise-linear ramp partition of unity, its extension to general linear
chains of $k \ge 2$ overlapping subdomains, and $2\pi$-periodic $k$-sector annular partitions of
unity descending to $\mathrm{AddCircle}(2\pi)$.

## Main declarations

* `Papers.arxiv_2311_00883.projectSubdomainInit` and
  `Papers.arxiv_2311_00883.liftSubdomainSol`: subdomain initial-condition POD projection
  $(\mathbf{V}^{(i)}_{r_i})^\top \mathbf{q}^{(i)}_{\mathrm{init}}$ and reduced-state lifting
  $\mathbf{V}^{(i)}_{r_i}\tilde{\mathbf{q}}^{(i)}$, with orthonormal round-trip identity
  `projectSubdomainInit_liftSubdomainSol`.
* `Papers.arxiv_2311_00883.zeroExtendSubdomain`, `Papers.arxiv_2311_00883.hadamardVec`, and
  `Papers.arxiv_2311_00883.reconstructFullDomain`: zero-padded subdomain extension, elementwise
  Hadamard product $\odot$, and weighted full-domain reconstruction
  $\sum_{i=1}^k \mathbf{r}^{(i)} \odot \mathbf{w}^{(i)}_{\mathrm{DD}\text{-}k}$, together with
  exact reconstruction (`reconstructFullDomain_eq_of_partitionOfUnity`), interior degree-of-freedom
  preservation (`reconstructFullDomain_interior_eq`), and convex-combination error propagation
  (`abs_reconstructFullDomain_sub_le`).
* `Papers.arxiv_2311_00883.dd3WeightLiteral`: literal transcription of the printed
  three-subdomain weight formula, together with general overlap midpoint sum-to-$1/2$ and
  discontinuity theorems (`dd3WeightLiteral_sum_midpoint_eq_half`,
  `dd3WeightLiteral_not_continuousOn_one`, `dd3WeightLiteral_not_both_continuous`) and the damped
  sinusoidal wave counterexample (`reconstruct_dampedWave_literal_ne`).
* `Papers.arxiv_2311_00883.dd3Weight` and `Papers.arxiv_2311_00883.ddChainWeight`: repaired
  three-subdomain and general $(m + 2)$-subdomain piecewise-linear partitions of unity, proving
  $[0, 1]$-range bounds, interior preservation, support containment, `ContinuousOn`, exact unit
  sum (`dd3Weight_sum_eq_one`, `ddChainWeight_sum_eq_one`), and exact damped-wave recovery
  (`reconstruct_dampedWave_eq`).
* `Papers.arxiv_2311_00883.ddPeriodicWeight` and
  `Papers.arxiv_2311_00883.ddPeriodicWeightCircle`: $2\pi$-periodic $(m + 2)$-sector annular
  partition of unity and its continuous quotient lift to `AddCircle (2 * Real.pi)`
  (`ddPeriodicWeight_sum_eq_one`, `ddPeriodicWeightCircle_sum_eq_one`, `rdre4Sector_sum_eq_one`).

## Source correspondence

* Subdomain initial-condition projection and lifting: Section 3.2.3 (`\label{subsubsec:DD_recon}`,
  lines 287–296).
* Interior preservation, zero-extension, and Hadamard full-domain assembly: Section 3.2.3
  (`\label{subsubsec:DD_recon}`,
  lines 298–336).
* Three-subdomain ramp weight functions: Section 3.2.3 (`\label{eq:DD_recon_func}`, lines 318–327).
* Arbitrary-$k$ chain and periodic annular extensions: Section 3.2.3 (line 337), Section 3.2.2
  (`\label{fig:DD_ex}`, line 265), and Section 4.3 (`\label{fig:RDE_DD_split}`, lines 418–422).

## Formalization Notes

In Section 3.2.3, Eq. (9) (`\label{eq:DD_recon_func}`, line 324 of `arXiv:2311.00883v1`), the
domain guard of the third piecewise branch (for $i = 2, 3$) is printed as
$x^{(i)}_{\mathrm{left}} < x < x^{(i-1)}_{\mathrm{right}}$ rather than
$x^{(i-1)}_{\mathrm{right}} < x < x^{(i)}_{\mathrm{left}}$. Because adjacent subdomain interiors
satisfy $x^{(i-1)}_{\mathrm{right}} < x^{(i)}_{\mathrm{left}}$, the printed interval is empty:
at the overlap midpoint $(x^{(1)}_{\mathrm{right}} + x^{(2)}_{\mathrm{left}}) / 2$, the literal
weights sum to $1 / 2$ rather than $1$, $r^{(2)}$ has a jump discontinuity at
$x^{(2)}_{\mathrm{left}}$, and reconstructing the damped sinusoid scales overlap values by $1 / 2$
(`dd3WeightLiteral_sum_midpoint_ne_one`, `dd3WeightLiteral_not_continuousOn_one`,
`reconstruct_dampedWave_literal_ne`). Reversing only that single printed guard yields the
continuous partition of unity `dd3Weight` (`dd3Weight_continuousOn`, `dd3Weight_sum_eq_one`).
-/

public section

namespace Papers.arxiv_2311_00883

open scoped Matrix

/-! ### Part 1: Subdomain Projection, Lifting, Zero-Extension, and Hadamard Assembly -/

/-- Projects a subdomain initial state `q_init_i` onto the reduced subspace spanned by the columns
of `V_r` via matrix-transpose multiplication `V_rᵀ *ᵥ q_init_i`. -/
def projectSubdomainInit {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (q_init_i : n_i → ℝ) : Fin r_i → ℝ := V_rᵀ *ᵥ q_init_i

lemma projectSubdomainInit_def {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (q_init_i : n_i → ℝ) :
    projectSubdomainInit V_r q_init_i = V_rᵀ *ᵥ q_init_i := by rfl

@[simp, grind =]
lemma projectSubdomainInit_apply {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (q_init_i : n_i → ℝ) (l : Fin r_i) :
    projectSubdomainInit V_r q_init_i l = ∑ a : n_i, V_r a l * q_init_i a := by
  unfold projectSubdomainInit Matrix.mulVec dotProduct; rfl

@[simp, grind =]
lemma projectSubdomainInit_zero {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) : projectSubdomainInit V_r 0 = 0 := by
  simp [projectSubdomainInit_def]

lemma projectSubdomainInit_add {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (u v : n_i → ℝ) :
    projectSubdomainInit V_r (u + v) =
      projectSubdomainInit V_r u + projectSubdomainInit V_r v := by
  simp only [projectSubdomainInit_def, Matrix.mulVec_add]

lemma projectSubdomainInit_smul {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (c : ℝ) (u : n_i → ℝ) :
    projectSubdomainInit V_r (c • u) = c • projectSubdomainInit V_r u := by
  simp only [projectSubdomainInit_def, Matrix.mulVec_smul]

/-- Lifts a reduced subdomain state `q_tilde` back to subdomain coordinates via `V_r *ᵥ q_tilde`. -/
def liftSubdomainSol {n_i : Type*} {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (q_tilde : Fin r_i → ℝ) : n_i → ℝ := V_r *ᵥ q_tilde

lemma liftSubdomainSol_def {n_i : Type*} {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (q_tilde : Fin r_i → ℝ) :
    liftSubdomainSol V_r q_tilde = V_r *ᵥ q_tilde := by rfl

@[simp, grind =]
lemma liftSubdomainSol_apply {n_i : Type*} {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (q_tilde : Fin r_i → ℝ) (a : n_i) :
    liftSubdomainSol V_r q_tilde a = ∑ l : Fin r_i, V_r a l * q_tilde l := by
  unfold liftSubdomainSol Matrix.mulVec dotProduct; rfl

@[simp, grind =]
lemma liftSubdomainSol_zero {n_i : Type*} {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) : liftSubdomainSol V_r 0 = 0 := by simp [liftSubdomainSol_def]

lemma liftSubdomainSol_add {n_i : Type*} {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (u v : Fin r_i → ℝ) :
    liftSubdomainSol V_r (u + v) = liftSubdomainSol V_r u + liftSubdomainSol V_r v := by
  simp only [liftSubdomainSol_def, Matrix.mulVec_add]

lemma liftSubdomainSol_smul {n_i : Type*} {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (c : ℝ) (u : Fin r_i → ℝ) :
    liftSubdomainSol V_r (c • u) = c • liftSubdomainSol V_r u := by
  simp only [liftSubdomainSol_def, Matrix.mulVec_smul]

/-- When `V_r` has orthonormal columns (`V_rᵀ * V_r = 1`), projecting a lifted reduced state
recovers the reduced state identically. -/
theorem projectSubdomainInit_liftSubdomainSol {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (h_orth : V_rᵀ * V_r = 1) (q_tilde : Fin r_i → ℝ) :
    projectSubdomainInit V_r (liftSubdomainSol V_r q_tilde) = q_tilde := by
  rw [projectSubdomainInit_def, liftSubdomainSol_def, Matrix.mulVec_mulVec, h_orth,
    Matrix.one_mulVec]

/-- When `V_r` has orthonormal columns and `q_init_i` lies in the column span of `V_r`, lifting its
projected reduced coordinates recovers `q_init_i` identically. -/
theorem liftSubdomainSol_projectSubdomainInit_of_mem_colSpan {n_i : Type*} [Fintype n_i] {r_i : ℕ}
    (V_r : Matrix n_i (Fin r_i) ℝ) (h_orth : V_rᵀ * V_r = 1) {q_init_i : n_i → ℝ}
    (h_span : ∃ c : Fin r_i → ℝ, V_r *ᵥ c = q_init_i) :
    liftSubdomainSol V_r (projectSubdomainInit V_r q_init_i) = q_init_i := by
  rcases h_span with ⟨c, rfl⟩
  rw [← liftSubdomainSol_def, projectSubdomainInit_liftSubdomainSol V_r h_orth]

/-- Extends a vector defined on a finite subdomain `S_i ⊆ Fin n` to the full domain `Fin n → ℝ` by
padding indices outside `S_i` with zeros. -/
def zeroExtendSubdomain {n : ℕ} (S_i : Finset (Fin n))
    (q_i : {a : Fin n // a ∈ S_i} → ℝ) : Fin n → ℝ :=
  fun a ↦ if ha : a ∈ S_i then q_i ⟨a, ha⟩ else 0

lemma zeroExtendSubdomain_def {n : ℕ} (S_i : Finset (Fin n))
    (q_i : {a : Fin n // a ∈ S_i} → ℝ) :
    zeroExtendSubdomain S_i q_i = fun a ↦ if ha : a ∈ S_i then q_i ⟨a, ha⟩ else 0 := by rfl

@[simp, grind =]
lemma zeroExtendSubdomain_of_mem {n : ℕ} (S_i : Finset (Fin n))
    (q_i : {a : Fin n // a ∈ S_i} → ℝ) {a : Fin n} (ha : a ∈ S_i) :
    zeroExtendSubdomain S_i q_i a = q_i ⟨a, ha⟩ := by simp [zeroExtendSubdomain_def, ha]

@[simp, grind =]
lemma zeroExtendSubdomain_of_notMem {n : ℕ} (S_i : Finset (Fin n))
    (q_i : {a : Fin n // a ∈ S_i} → ℝ) {a : Fin n} (ha : a ∉ S_i) :
    zeroExtendSubdomain S_i q_i a = 0 := by simp [zeroExtendSubdomain_def, ha]

@[simp, grind =]
lemma zeroExtendSubdomain_zero {n : ℕ} (S_i : Finset (Fin n)) :
    zeroExtendSubdomain S_i 0 = 0 := by ext a; by_cases ha : a ∈ S_i <;> simp [ha]

lemma zeroExtendSubdomain_add {n : ℕ} (S_i : Finset (Fin n))
    (u v : {a : Fin n // a ∈ S_i} → ℝ) :
    zeroExtendSubdomain S_i (u + v) =
      zeroExtendSubdomain S_i u + zeroExtendSubdomain S_i v := by
  ext a; by_cases ha : a ∈ S_i <;> simp [ha]

lemma zeroExtendSubdomain_smul {n : ℕ} (S_i : Finset (Fin n)) (c : ℝ)
    (u : {a : Fin n // a ∈ S_i} → ℝ) :
    zeroExtendSubdomain S_i (c • u) = c • zeroExtendSubdomain S_i u := by
  ext a; by_cases ha : a ∈ S_i <;> simp [ha]

/-- Any nonzero entry of `zeroExtendSubdomain S_i q_i` lies in `S_i`. -/
lemma zeroExtendSubdomain_mem_of_ne_zero {n : ℕ} (S_i : Finset (Fin n))
    (q_i : {a : Fin n // a ∈ S_i} → ℝ) {a : Fin n}
    (hne : zeroExtendSubdomain S_i q_i a ≠ 0) : a ∈ S_i := by
  by_contra ha; exact hne (zeroExtendSubdomain_of_notMem S_i q_i ha)

/-- Elementwise (Hadamard) product of two real-valued vectors on a common index type. -/
def hadamardVec {α : Type*} (u v : α → ℝ) : α → ℝ := fun a ↦ u a * v a
lemma hadamardVec_def {α : Type*} (u v : α → ℝ) : hadamardVec u v = fun a ↦ u a * v a := by rfl

@[simp, grind =]
lemma hadamardVec_apply {α : Type*} (u v : α → ℝ) (a : α) : hadamardVec u v a = u a * v a := by rfl

lemma hadamardVec_comm {α : Type*} (u v : α → ℝ) : hadamardVec u v = hadamardVec v u := by
  ext a; exact mul_comm (u a) (v a)
lemma hadamardVec_assoc {α : Type*} (u v w : α → ℝ) :
    hadamardVec (hadamardVec u v) w = hadamardVec u (hadamardVec v w) := by
  ext a; exact mul_assoc (u a) (v a) (w a)

@[simp, grind =]
lemma hadamardVec_zero_left {α : Type*} (v : α → ℝ) : hadamardVec 0 v = 0 := by ext a; simp
@[simp, grind =]
lemma hadamardVec_zero_right {α : Type*} (u : α → ℝ) : hadamardVec u 0 = 0 := by ext a; simp
@[simp, grind =]
lemma hadamardVec_one_left {α : Type*} (v : α → ℝ) : hadamardVec 1 v = v := by ext a; simp
@[simp, grind =]
lemma hadamardVec_one_right {α : Type*} (u : α → ℝ) : hadamardVec u 1 = u := by ext a; simp

lemma hadamardVec_add_left {α : Type*} (u₁ u₂ v : α → ℝ) :
    hadamardVec (u₁ + u₂) v = hadamardVec u₁ v + hadamardVec u₂ v := by
  ext a; exact add_mul (u₁ a) (u₂ a) (v a)
lemma hadamardVec_add_right {α : Type*} (u v₁ v₂ : α → ℝ) :
    hadamardVec u (v₁ + v₂) = hadamardVec u v₁ + hadamardVec u v₂ := by
  ext a; exact mul_add (u a) (v₁ a) (v₂ a)
lemma hadamardVec_smul_left {α : Type*} (c : ℝ) (u v : α → ℝ) :
    hadamardVec (c • u) v = c • hadamardVec u v := by ext a; exact mul_assoc c (u a) (v a)
lemma hadamardVec_smul_right {α : Type*} (c : ℝ) (u v : α → ℝ) :
    hadamardVec u (c • v) = c • hadamardVec u v := by
  ext a; simpa [hadamardVec_apply] using mul_left_comm (u a) c (v a)

/-- Reconstructs a full-domain vector in `Fin n → ℝ` from `k` subdomain vectors `q_sub i` by
summing the Hadamard products of weight vectors `r_vec i` with the zero-extended subdomain
vectors. -/
def reconstructFullDomain {k n : ℕ} (S : Fin k → Finset (Fin n))
    (r_vec : Fin k → Fin n → ℝ) (q_sub : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ) : Fin n → ℝ :=
  ∑ i : Fin k, hadamardVec (r_vec i) (zeroExtendSubdomain (S i) (q_sub i))

lemma reconstructFullDomain_def {k n : ℕ} (S : Fin k → Finset (Fin n))
    (r_vec : Fin k → Fin n → ℝ) (q_sub : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ) :
    reconstructFullDomain S r_vec q_sub =
      ∑ i : Fin k, hadamardVec (r_vec i) (zeroExtendSubdomain (S i) (q_sub i)) := by rfl

@[simp, grind =]
lemma reconstructFullDomain_apply {k n : ℕ} (S : Fin k → Finset (Fin n))
    (r_vec : Fin k → Fin n → ℝ) (q_sub : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ) (a : Fin n) :
    reconstructFullDomain S r_vec q_sub a =
      ∑ i : Fin k, r_vec i a * zeroExtendSubdomain (S i) (q_sub i) a := by
  simp [reconstructFullDomain_def]

/-- Specialization of `reconstructFullDomain` to three subdomains (`k = 3`). -/
lemma reconstructFullDomain_fin3 {n : ℕ} (S : Fin 3 → Finset (Fin n))
    (r_vec : Fin 3 → Fin n → ℝ) (q_sub : ∀ i : Fin 3, {a : Fin n // a ∈ S i} → ℝ) :
    reconstructFullDomain S r_vec q_sub =
      hadamardVec (r_vec 0) (zeroExtendSubdomain (S 0) (q_sub 0)) +
      hadamardVec (r_vec 1) (zeroExtendSubdomain (S 1) (q_sub 1)) +
      hadamardVec (r_vec 2) (zeroExtendSubdomain (S 2) (q_sub 2)) := by
  rw [reconstructFullDomain_def, Fin.sum_univ_three]

/-- Abstract exact reconstruction theorem: if each weight vector `r_vec i` is supported inside
`S i`, the weights form a discrete partition of unity at every degree of freedom, and the subdomain
vectors agree with a global vector `q` on their respective subdomains, then `reconstructFullDomain`
recovers `q` identically. -/
theorem reconstructFullDomain_eq_of_partitionOfUnity {k n : ℕ}
    (S : Fin k → Finset (Fin n)) (r_vec : Fin k → Fin n → ℝ)
    (q_sub : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ) (q : Fin n → ℝ)
    (h_supp : ∀ (i : Fin k) (a : Fin n), r_vec i a ≠ 0 → a ∈ S i)
    (h_pou : ∀ a : Fin n, ∑ i : Fin k, r_vec i a = 1)
    (h_cons : ∀ (i : Fin k) (a : Fin n) (ha : a ∈ S i), q_sub i ⟨a, ha⟩ = q a) :
    reconstructFullDomain S r_vec q_sub = q := by
  ext a; rw [reconstructFullDomain_apply]
  have h_term : ∀ i : Fin k,
      r_vec i a * zeroExtendSubdomain (S i) (q_sub i) a = r_vec i a * q a := fun i ↦ by
    by_cases hr : r_vec i a = 0
    · simp [hr]
    · have ha : a ∈ S i := h_supp i a hr
      rw [zeroExtendSubdomain_of_mem (S i) (q_sub i) ha, h_cons i a ha]
  simp_rw [h_term, ← Finset.sum_mul, h_pou a, one_mul]

/-- End-to-end lifting and full-domain assembly: if each reduced solution `q_tilde i` lifts to the
subdomain restriction of `q`, then Hadamard assembly under a supported discrete partition of unity
recovers `q`. -/
theorem reconstructFullDomain_liftSubdomainSol_eq {k n : ℕ}
    (S : Fin k → Finset (Fin n)) (r_ : Fin k → ℕ)
    (V_r : ∀ i : Fin k, Matrix {a : Fin n // a ∈ S i} (Fin (r_ i)) ℝ)
    (q_tilde : ∀ i : Fin k, Fin (r_ i) → ℝ)
    (r_vec : Fin k → Fin n → ℝ) (q : Fin n → ℝ)
    (h_supp : ∀ (i : Fin k) (a : Fin n), r_vec i a ≠ 0 → a ∈ S i)
    (h_pou : ∀ a : Fin n, ∑ i : Fin k, r_vec i a = 1)
    (h_lift : ∀ (i : Fin k) (a : Fin n) (ha : a ∈ S i),
      liftSubdomainSol (V_r i) (q_tilde i) ⟨a, ha⟩ = q a) :
    reconstructFullDomain S r_vec (fun i ↦ liftSubdomainSol (V_r i) (q_tilde i)) = q :=
  reconstructFullDomain_eq_of_partitionOfUnity S r_vec _ q h_supp h_pou h_lift

/-- Interior degree-of-freedom preservation: if `a ∈ S i₀` has unit weight for subdomain `i₀` and
zero weight for all other subdomains, then `reconstructFullDomain` maps `q_sub i₀ ⟨a, ha⟩` directly
to index `a` regardless of the values on other subdomains. -/
theorem reconstructFullDomain_interior_eq {k n : ℕ}
    (S : Fin k → Finset (Fin n)) (r_vec : Fin k → Fin n → ℝ)
    (q_sub : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ)
    {i₀ : Fin k} {a : Fin n} (ha : a ∈ S i₀)
    (h_one : r_vec i₀ a = 1) (h_zero : ∀ j : Fin k, j ≠ i₀ → r_vec j a = 0) :
    reconstructFullDomain S r_vec q_sub a = q_sub i₀ ⟨a, ha⟩ := by
  rw [reconstructFullDomain_apply, Finset.sum_eq_single i₀]
  · rw [h_one, one_mul, zeroExtendSubdomain_of_mem (S i₀) (q_sub i₀) ha]
  · intro j _ hj; rw [h_zero j hj, zero_mul]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- Pointwise convex-combination error bound: under nonnegative weights summing to `1` and
supported in `S i`, if every subdomain approximation at `a` has error at most `ε`, then the
reconstructed full-domain entry at `a` also has error at most `ε`. -/
theorem abs_reconstructFullDomain_sub_le {k n : ℕ}
    (S : Fin k → Finset (Fin n)) (r_vec : Fin k → Fin n → ℝ)
    (q_sub : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ) (q : Fin n → ℝ)
    {a : Fin n} {ε : ℝ}
    (h_nonneg : ∀ i : Fin k, 0 ≤ r_vec i a)
    (h_pou : ∑ i : Fin k, r_vec i a = 1)
    (h_supp : ∀ i : Fin k, r_vec i a ≠ 0 → a ∈ S i)
    (h_err : ∀ (i : Fin k) (ha : a ∈ S i), |q_sub i ⟨a, ha⟩ - q a| ≤ ε) :
    |reconstructFullDomain S r_vec q_sub a - q a| ≤ ε := by
  have h_diff :
      reconstructFullDomain S r_vec q_sub a - q a =
        ∑ i : Fin k, r_vec i a * (zeroExtendSubdomain (S i) (q_sub i) a - q a) := by
    rw [reconstructFullDomain_apply]
    calc
      (∑ i : Fin k, r_vec i a * zeroExtendSubdomain (S i) (q_sub i) a) - q a =
          (∑ i : Fin k, r_vec i a * zeroExtendSubdomain (S i) (q_sub i) a) -
            (∑ i : Fin k, r_vec i a) * q a := by rw [h_pou, one_mul]
      _ = ∑ i : Fin k, r_vec i a * (zeroExtendSubdomain (S i) (q_sub i) a - q a) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_diff]
  calc
    |∑ i : Fin k, r_vec i a * (zeroExtendSubdomain (S i) (q_sub i) a - q a)| ≤
        ∑ i : Fin k, |r_vec i a * (zeroExtendSubdomain (S i) (q_sub i) a - q a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, r_vec i a * ε := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (h_nonneg i)]
      by_cases hr : r_vec i a = 0
      · simp [hr]
      · have ha : a ∈ S i := h_supp i hr
        rw [zeroExtendSubdomain_of_mem (S i) (q_sub i) ha]
        exact mul_le_mul_of_nonneg_left (h_err i ha) (h_nonneg i)
    _ = ε := by rw [← Finset.sum_mul, h_pou, one_mul]

/-! ### Part 2: Literal Printed Three-Subdomain Weights and Counterexamples -/

/-- The three-subdomain weight functions with the literal printed branch inequalities, where the
third branch uses `x_left i < x ∧ x < x_right (i - 1)`. -/
noncomputable def dd3WeightLiteral (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  if x_left i ≤ x ∧ x ≤ x_right i then 1
  else if h2 : ∃ hi : (i : ℕ) + 1 < 3, x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ then
    (x - x_left ⟨(i : ℕ) + 1, h2.1⟩) / (x_right i - x_left ⟨(i : ℕ) + 1, h2.1⟩)
  else if h3 : ∃ hi : 0 < (i : ℕ), x_left i < x ∧ x < x_right ⟨(i : ℕ) - 1, by omega⟩ then
    (x - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩) /
      (x_left i - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩)
  else 0

lemma dd3WeightLiteral_def (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    dd3WeightLiteral x_left x_right i x =
      if x_left i ≤ x ∧ x ≤ x_right i then 1
      else if h2 : ∃ hi : (i : ℕ) + 1 < 3, x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ then
        (x - x_left ⟨(i : ℕ) + 1, h2.1⟩) / (x_right i - x_left ⟨(i : ℕ) + 1, h2.1⟩)
      else if h3 : ∃ hi : 0 < (i : ℕ), x_left i < x ∧ x < x_right ⟨(i : ℕ) - 1, by omega⟩ then
        (x - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩) /
          (x_left i - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩)
      else 0 := by rfl

/-- Explicit branch characterization of `dd3WeightLiteral` on the first subdomain (`i = 0`). -/
lemma dd3WeightLiteral_zero_apply (x_left x_right : Fin 3 → ℝ) (x : ℝ) :
    dd3WeightLiteral x_left x_right 0 x =
      if x_left 0 ≤ x ∧ x ≤ x_right 0 then 1
      else if x_right 0 < x ∧ x < x_left 1 then (x - x_left 1) / (x_right 0 - x_left 1)
      else 0 := by
  rw [dd3WeightLiteral_def]
  by_cases h1 : x_left 0 ≤ x ∧ x ≤ x_right 0
  · split_ifs; rfl
  · by_cases h2 : x_right 0 < x ∧ x < x_left 1
    · have h2e : ∃ hi : ((0 : Fin 3) : ℕ) + 1 < 3,
          x_right 0 < x ∧ x < x_left ⟨((0 : Fin 3) : ℕ) + 1, hi⟩ := ⟨by decide, h2⟩
      split_ifs; rfl
    · have h2e : ¬ ∃ hi : ((0 : Fin 3) : ℕ) + 1 < 3,
          x_right 0 < x ∧ x < x_left ⟨((0 : Fin 3) : ℕ) + 1, hi⟩ := fun ⟨_, h⟩ ↦ h2 h
      have h3e : ¬ ∃ hi : 0 < ((0 : Fin 3) : ℕ),
          x_left 0 < x ∧ x < x_right ⟨((0 : Fin 3) : ℕ) - 1, by omega⟩ :=
        fun ⟨h, _⟩ ↦ absurd h (by decide)
      split_ifs; rfl

/-- Explicit branch characterization of `dd3WeightLiteral` on the middle subdomain (`i = 1`). -/
lemma dd3WeightLiteral_one_apply (x_left x_right : Fin 3 → ℝ) (x : ℝ) :
    dd3WeightLiteral x_left x_right 1 x =
      if x_left 1 ≤ x ∧ x ≤ x_right 1 then 1
      else if x_right 1 < x ∧ x < x_left 2 then (x - x_left 2) / (x_right 1 - x_left 2)
      else if x_left 1 < x ∧ x < x_right 0 then (x - x_right 0) / (x_left 1 - x_right 0)
      else 0 := by
  rw [dd3WeightLiteral_def]
  by_cases h1 : x_left 1 ≤ x ∧ x ≤ x_right 1
  · split_ifs; rfl
  · by_cases h2 : x_right 1 < x ∧ x < x_left 2
    · have h2e : ∃ hi : ((1 : Fin 3) : ℕ) + 1 < 3,
          x_right 1 < x ∧ x < x_left ⟨((1 : Fin 3) : ℕ) + 1, hi⟩ := ⟨by decide, h2⟩
      split_ifs; rfl
    · have h2e : ¬ ∃ hi : ((1 : Fin 3) : ℕ) + 1 < 3,
          x_right 1 < x ∧ x < x_left ⟨((1 : Fin 3) : ℕ) + 1, hi⟩ := fun ⟨_, h⟩ ↦ h2 h
      by_cases h3 : x_left 1 < x ∧ x < x_right 0
      · have h3e : ∃ hi : 0 < ((1 : Fin 3) : ℕ),
            x_left 1 < x ∧ x < x_right ⟨((1 : Fin 3) : ℕ) - 1, by omega⟩ := ⟨by decide, h3⟩
        split_ifs; rfl
      · have h3e : ¬ ∃ hi : 0 < ((1 : Fin 3) : ℕ),
            x_left 1 < x ∧ x < x_right ⟨((1 : Fin 3) : ℕ) - 1, by omega⟩ := fun ⟨_, h⟩ ↦ h3 h
        split_ifs; rfl

/-- Explicit branch characterization of `dd3WeightLiteral` on the third subdomain (`i = 2`). -/
lemma dd3WeightLiteral_two_apply (x_left x_right : Fin 3 → ℝ) (x : ℝ) :
    dd3WeightLiteral x_left x_right 2 x =
      if x_left 2 ≤ x ∧ x ≤ x_right 2 then 1
      else if x_left 2 < x ∧ x < x_right 1 then (x - x_right 1) / (x_left 2 - x_right 1)
      else 0 := by
  rw [dd3WeightLiteral_def]
  by_cases h1 : x_left 2 ≤ x ∧ x ≤ x_right 2
  · split_ifs; rfl
  · have h2e : ¬ ∃ hi : ((2 : Fin 3) : ℕ) + 1 < 3,
        x_right 2 < x ∧ x < x_left ⟨((2 : Fin 3) : ℕ) + 1, hi⟩ := fun ⟨h, _⟩ ↦ absurd h (by decide)
    by_cases h3 : x_left 2 < x ∧ x < x_right 1
    · have h3e : ∃ hi : 0 < ((2 : Fin 3) : ℕ),
          x_left 2 < x ∧ x < x_right ⟨((2 : Fin 3) : ℕ) - 1, by omega⟩ := ⟨by decide, h3⟩
      split_ifs; rfl
    · have h3e : ¬ ∃ hi : 0 < ((2 : Fin 3) : ℕ),
          x_left 2 < x ∧ x < x_right ⟨((2 : Fin 3) : ℕ) - 1, by omega⟩ := fun ⟨_, h⟩ ↦ h3 h
      split_ifs; rfl

/-- On each subdomain interior `[x_left i, x_right i]`, `dd3WeightLiteral` evaluates to `1`. -/
lemma dd3WeightLiteral_of_mem_interior (x_left x_right : Fin 3 → ℝ) (i : Fin 3) {x : ℝ}
    (hx : x ∈ Set.Icc (x_left i) (x_right i)) :
    dd3WeightLiteral x_left x_right i x = 1 := by simp [dd3WeightLiteral_def, hx.1, hx.2]

private lemma not_continuousOn_of_Ioo_zero_right_one {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ s) (hb : b ∈ s)
    (hz : ∀ x ∈ Set.Ioo a b, f x = 0) (hone : f b = 1) : ¬ ContinuousOn f s := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont b hb) (1 / 2) (by norm_num)
  let x := max ((a + b) / 2) (b - δ / 2)
  have hx_mem : x ∈ Set.Ioo a b :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
  have hdist : dist x b < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hx_mem.2])]
    linarith [le_max_right ((a + b) / 2) (b - δ / 2)]
  have hlt := hball (hsub hx_mem) hdist
  rw [hz x hx_mem, hone, Real.dist_eq] at hlt; norm_num at hlt

private lemma not_continuousOn_of_Ioo_zero_left_one {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ s) (ha : a ∈ s)
    (hz : ∀ x ∈ Set.Ioo a b, f x = 0) (hone : f a = 1) : ¬ ContinuousOn f s := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont a ha) (1 / 2) (by norm_num)
  let x := min ((a + b) / 2) (a + δ / 2)
  have hx_mem : x ∈ Set.Ioo a b :=
    ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hdist : dist x a < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hx_mem.1])]
    linarith [min_le_right ((a + b) / 2) (a + δ / 2)]
  have hlt := hball (hsub hx_mem) hdist
  rw [hz x hx_mem, hone, Real.dist_eq] at hlt; norm_num at hlt

/-- At the midpoint of the first overlap `(x_right 0, x_left 1)`, the literal first weight
evaluates to `1 / 2`. -/
theorem dd3WeightLiteral_zero_midpoint {x_left x_right : Fin 3 → ℝ} (h01 : x_right 0 < x_left 1) :
    dd3WeightLiteral x_left x_right 0 ((x_right 0 + x_left 1) / 2) = 1 / 2 := by
  rw [dd3WeightLiteral_zero_apply]; split_ifs with h1 h2
  · linarith [h1.2]
  · have hne : x_right 0 - x_left 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  · exfalso; exact h2 ⟨by linarith, by linarith⟩

/-- Throughout the first overlap `(x_right 0, x_left 1)`, the literal second weight vanishes
identically because its printed left-overlap guard has reversed bounds. -/
theorem dd3WeightLiteral_one_eq_zero_on_first_overlap {x_left x_right : Fin 3 → ℝ}
    (h1 : x_left 1 ≤ x_right 1) {x : ℝ} (hx : x ∈ Set.Ioo (x_right 0) (x_left 1)) :
    dd3WeightLiteral x_left x_right 1 x = 0 := by
  rw [dd3WeightLiteral_one_apply]; rcases hx with ⟨hxr, hxl⟩
  split_ifs with ha hb hc
  · linarith [ha.1]
  · linarith [hb.1]
  · linarith [hc.1]
  · rfl

/-- Throughout the first overlap `(x_right 0, x_left 1)`, the literal third weight vanishes. -/
theorem dd3WeightLiteral_two_eq_zero_on_first_overlap {x_left x_right : Fin 3 → ℝ}
    (h1 : x_left 1 ≤ x_right 1) (h12 : x_right 1 < x_left 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (x_right 0) (x_left 1)) :
    dd3WeightLiteral x_left x_right 2 x = 0 := by
  rw [dd3WeightLiteral_two_apply]; rcases hx with ⟨_, hxl⟩
  split_ifs with ha hb
  · linarith [ha.1]
  · linarith [hb.1]
  · rfl

/-- For any ordered three-subdomain configuration with nonempty overlaps, the literal weights sum
to `1 / 2` at the midpoint `(x_right 0 + x_left 1) / 2` of the first overlap. -/
theorem dd3WeightLiteral_sum_midpoint_eq_half {x_left x_right : Fin 3 → ℝ}
    (h01 : x_right 0 < x_left 1) (h1 : x_left 1 ≤ x_right 1) (h12 : x_right 1 < x_left 2) :
    ∑ i : Fin 3, dd3WeightLiteral x_left x_right i ((x_right 0 + x_left 1) / 2) = 1 / 2 := by
  have hmid : (x_right 0 + x_left 1) / 2 ∈ Set.Ioo (x_right 0) (x_left 1) :=
    ⟨by linarith, by linarith⟩
  rw [Fin.sum_univ_three, dd3WeightLiteral_zero_midpoint h01,
    dd3WeightLiteral_one_eq_zero_on_first_overlap h1 hmid,
    dd3WeightLiteral_two_eq_zero_on_first_overlap h1 h12 hmid]; ring

/-- Corollary: for any ordered three-subdomain configuration with nonempty overlaps, the literal
weights fail to form a partition of unity on `[x_left 0, x_right 2]`. -/
theorem dd3WeightLiteral_sum_midpoint_ne_one {x_left x_right : Fin 3 → ℝ}
    (h01 : x_right 0 < x_left 1) (h1 : x_left 1 ≤ x_right 1) (h12 : x_right 1 < x_left 2) :
    ∑ i : Fin 3, dd3WeightLiteral x_left x_right i ((x_right 0 + x_left 1) / 2) ≠ 1 := by
  rw [dd3WeightLiteral_sum_midpoint_eq_half h01 h1 h12]; norm_num

/-- For any ordered three-subdomain configuration with nonempty overlaps, `dd3WeightLiteral` for
the middle subdomain (`i = 1`) is discontinuous on `[x_left 0, x_right 2]`. -/
theorem dd3WeightLiteral_not_continuousOn_one {x_left x_right : Fin 3 → ℝ}
    (h0 : x_left 0 ≤ x_right 0) (h01 : x_right 0 < x_left 1)
    (h1 : x_left 1 ≤ x_right 1) (h12 : x_right 1 < x_left 2)
    (h2 : x_left 2 ≤ x_right 2) :
    ¬ ContinuousOn (dd3WeightLiteral x_left x_right 1) (Set.Icc (x_left 0) (x_right 2)) := by
  refine not_continuousOn_of_Ioo_zero_right_one h01 ?_ ⟨by linarith, by linarith⟩
    (fun x hx ↦ dd3WeightLiteral_one_eq_zero_on_first_overlap h1 hx)
    (dd3WeightLiteral_of_mem_interior x_left x_right 1 ⟨le_refl _, h1⟩)
  exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Order-independent impossibility: for any `x_left, x_right : Fin 3 → ℝ` with
`x_left 0 < x_right 0`, `x_left 1 < x_right 1`, and `x_right 0 ≠ x_left 1` (regardless of whether
`x_right 0 < x_left 1` or `x_left 1 < x_right 0`), `dd3WeightLiteral` cannot be continuous on `ℝ`
for both `i = 0` and `i = 1`. -/
theorem dd3WeightLiteral_not_both_continuous {x_left x_right : Fin 3 → ℝ}
    (h0 : x_left 0 < x_right 0) (h1 : x_left 1 < x_right 1) (hne : x_right 0 ≠ x_left 1) :
    ¬ (Continuous (dd3WeightLiteral x_left x_right 0) ∧
        Continuous (dd3WeightLiteral x_left x_right 1)) := by
  rintro ⟨hc0, hc1⟩
  rcases lt_trichotomy (x_right 0) (x_left 1) with hlt | heq | hgt
  · exact not_continuousOn_of_Ioo_zero_right_one hlt (Set.subset_univ _) trivial
      (fun x hx ↦ dd3WeightLiteral_one_eq_zero_on_first_overlap h1.le hx)
      (dd3WeightLiteral_of_mem_interior x_left x_right 1 ⟨le_refl _, h1.le⟩)
      hc1.continuousOn
  · exact hne heq
  · refine not_continuousOn_of_Ioo_zero_left_one (a := x_right 0) (b := x_right 0 + 1)
      (by linarith) (Set.subset_univ _) trivial ?_
      (dd3WeightLiteral_of_mem_interior x_left x_right 0 ⟨h0.le, le_refl _⟩) hc0.continuousOn
    intro x hx; rw [dd3WeightLiteral_zero_apply]
    split_ifs with ha hb
    · linarith [ha.2, hx.1]
    · linarith [hb.2, hx.1, hgt]
    · rfl

/-- Stationary damped sinusoidal wave $x \mapsto e^{-x}\cos x$ used to illustrate overlapping
three-subdomain reconstruction. -/
noncomputable def dampedWave (x : ℝ) : ℝ := Real.exp (-x) * Real.cos x
lemma dampedWave_def (x : ℝ) : dampedWave x = Real.exp (-x) * Real.cos x := by rfl

@[simp, grind =]
lemma dampedWave_apply (x : ℝ) : dampedWave x = Real.exp (-x) * Real.cos x := by rfl

/-- At `x = 3 / 2` (inside `[0, π / 2)` since `π > 3`), the damped sinusoidal wave is strictly
positive. -/
theorem dampedWave_three_halves_pos : 0 < dampedWave (3 / 2) :=
  (dampedWave_def _).symm ▸ mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)

/-- Left interior delimiters `[0, 2, 4]` for the three-subdomain split of `[0, 5]`. -/
def dampedWaveLeft : Fin 3 → ℝ := ![0, 2, 4]
/-- Right interior delimiters `[1, 3, 5]` for the three-subdomain split of `[0, 5]`. -/
def dampedWaveRight : Fin 3 → ℝ := ![1, 3, 5]
/-- Five-point spatial grid `[1/2, 3/2, 5/2, 7/2, 9/2]` sampling all interiors and overlaps. -/
noncomputable def dampedWaveGrid : Fin 5 → ℝ := ![1 / 2, 3 / 2, 5 / 2, 7 / 2, 9 / 2]
/-- Discrete index subsets of `Fin 5` corresponding to `[0, 2]`, `[1, 4]`, and `[3, 5]`. -/
def dampedWaveSubdomain : Fin 3 → Finset (Fin 5) := ![{0, 1}, {1, 2, 3}, {3, 4}]

/-- Membership in `dampedWaveSubdomain 0` coincides with grid coordinates in `[0, 2]`. -/
lemma mem_dampedWaveSubdomain_zero_iff (a : Fin 5) :
    a ∈ dampedWaveSubdomain 0 ↔ dampedWaveGrid a ∈ Set.Icc (0 : ℝ) 2 := by
  fin_cases a <;> simp [dampedWaveSubdomain, dampedWaveGrid] <;> norm_num

/-- Membership in `dampedWaveSubdomain 1` coincides with grid coordinates in `[1, 4]`. -/
lemma mem_dampedWaveSubdomain_one_iff (a : Fin 5) :
    a ∈ dampedWaveSubdomain 1 ↔ dampedWaveGrid a ∈ Set.Icc (1 : ℝ) 4 := by
  fin_cases a <;> simp [dampedWaveSubdomain, dampedWaveGrid] <;> norm_num

/-- Membership in `dampedWaveSubdomain 2` coincides with grid coordinates in `[3, 5]`. -/
lemma mem_dampedWaveSubdomain_two_iff (a : Fin 5) :
    a ∈ dampedWaveSubdomain 2 ↔ dampedWaveGrid a ∈ Set.Icc (3 : ℝ) 5 := by
  fin_cases a <;> simp [dampedWaveSubdomain, dampedWaveGrid] <;> norm_num

/-- Full-domain evaluation of `dampedWave` on `dampedWaveGrid`. -/
noncomputable def dampedWaveVec : Fin 5 → ℝ := fun a ↦ dampedWave (dampedWaveGrid a)
@[simp, grind =] lemma dampedWaveVec_apply (a : Fin 5) :
    dampedWaveVec a = dampedWave (dampedWaveGrid a) := by rfl

/-- Exact subdomain restrictions of `dampedWaveVec` to `dampedWaveSubdomain i`. -/
noncomputable def dampedWaveSub (i : Fin 3) :
    {a : Fin 5 // a ∈ dampedWaveSubdomain i} → ℝ := fun a ↦ dampedWaveVec a.1
@[simp, grind =] lemma dampedWaveSub_apply (i : Fin 3)
    (a : {a : Fin 5 // a ∈ dampedWaveSubdomain i}) : dampedWaveSub i a = dampedWaveVec a.1 := by rfl

/-- Discrete weight vectors obtained by evaluating `dd3WeightLiteral` on `dampedWaveGrid`. -/
noncomputable def dampedWaveWeightLiteral (i : Fin 3) : Fin 5 → ℝ :=
  fun a ↦ dd3WeightLiteral dampedWaveLeft dampedWaveRight i (dampedWaveGrid a)
@[simp, grind =] lemma dampedWaveWeightLiteral_apply (i : Fin 3) (a : Fin 5) :
    dampedWaveWeightLiteral i a =
      dd3WeightLiteral dampedWaveLeft dampedWaveRight i (dampedWaveGrid a) := by rfl

/-- Reconstructing the exact subdomain restrictions of `dampedWave` using the literal printed
weights `dd3WeightLiteral` at overlap grid index `1` (`x = 3 / 2`) yields
`(1 / 2) * dampedWave (3 / 2)` instead of `dampedWave (3 / 2)`. -/
theorem reconstruct_dampedWave_literal_at_one :
    reconstructFullDomain dampedWaveSubdomain dampedWaveWeightLiteral dampedWaveSub 1 =
      (1 / 2) * dampedWave (3 / 2) := by
  have hmid : dampedWaveGrid 1 = (dampedWaveRight 0 + dampedWaveLeft 1) / 2 := by
    simp [dampedWaveGrid, dampedWaveRight, dampedWaveLeft]; norm_num
  have hgrid : dampedWaveGrid 1 = 3 / 2 := by simp [dampedWaveGrid]
  have h0 : dampedWaveWeightLiteral 0 1 = 1 / 2 := by
    change dd3WeightLiteral dampedWaveLeft dampedWaveRight 0 (dampedWaveGrid 1) = 1 / 2
    rw [hmid]
    exact dd3WeightLiteral_zero_midpoint (by simp [dampedWaveLeft, dampedWaveRight])
  have h1 : dampedWaveWeightLiteral 1 1 = 0 := by
    change dd3WeightLiteral dampedWaveLeft dampedWaveRight 1 (dampedWaveGrid 1) = 0
    refine dd3WeightLiteral_one_eq_zero_on_first_overlap
      (by simp [dampedWaveLeft, dampedWaveRight]; norm_num) ?_
    simp [dampedWaveGrid, dampedWaveRight, dampedWaveLeft]; norm_num
  have h2 : dampedWaveWeightLiteral 2 1 = 0 := by
    change dd3WeightLiteral dampedWaveLeft dampedWaveRight 2 (dampedWaveGrid 1) = 0
    refine dd3WeightLiteral_two_eq_zero_on_first_overlap
      (by simp [dampedWaveLeft, dampedWaveRight]; norm_num)
      (by simp [dampedWaveLeft, dampedWaveRight]; norm_num) ?_
    simp [dampedWaveGrid, dampedWaveRight, dampedWaveLeft]; norm_num
  have hm0 : (1 : Fin 5) ∈ dampedWaveSubdomain 0 := by decide
  rw [reconstructFullDomain_apply, Fin.sum_univ_three, h0, h1, h2,
    zeroExtendSubdomain_of_mem _ _ hm0]
  simp [dampedWaveSub, dampedWaveVec, hgrid]

/-- At grid index `1` (`x = 3 / 2`), full-domain reconstruction with `dd3WeightLiteral` strictly
disagrees with the true sampled wave `dampedWaveVec`. -/
theorem reconstruct_dampedWave_literal_ne_at_one :
    reconstructFullDomain dampedWaveSubdomain dampedWaveWeightLiteral dampedWaveSub 1 ≠
      dampedWaveVec 1 := by
  rw [reconstruct_dampedWave_literal_at_one]
  have hpos : 0 < dampedWave (3 / 2) := dampedWave_three_halves_pos
  have hv : dampedWaveVec 1 = dampedWave (3 / 2) := by simp [dampedWaveVec, dampedWaveGrid]
  rw [hv]; linarith

/-- Full-domain reconstruction of exact subdomain evaluations using `dd3WeightLiteral` fails to
recover `dampedWaveVec`. -/
theorem reconstruct_dampedWave_literal_ne :
    reconstructFullDomain dampedWaveSubdomain dampedWaveWeightLiteral dampedWaveSub ≠
      dampedWaveVec :=
  fun h ↦ reconstruct_dampedWave_literal_ne_at_one (congr_fun h 1)

/-! ### Part 3: Repaired Three-Subdomain Ramp Partition of Unity -/

private noncomputable def rampTransition (a b x : ℝ) : ℝ :=
  min 1 (max 0 ((x - a) / (b - a)))

private lemma rampTransition_continuous (a b : ℝ) : Continuous (rampTransition a b) := by
  unfold rampTransition
  exact continuous_const.min
    (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

private lemma rampTransition_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    rampTransition a b x = 0 := by
  unfold rampTransition
  have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left hle, min_eq_right (by norm_num)]

private lemma rampTransition_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    rampTransition a b x = 1 := by
  unfold rampTransition
  have hge : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  rw [max_eq_right (by linarith), min_eq_left hge]

private lemma rampTransition_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    rampTransition a b x = (x - a) / (b - a) := by
  unfold rampTransition; rcases hx with ⟨hax, hxb⟩
  rw [max_eq_right (div_nonneg (by linarith) (by linarith)),
    min_eq_right ((div_le_one (by linarith)).mpr (by linarith))]

private lemma one_sub_rampTransition_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    1 - rampTransition a b x = (x - b) / (a - b) := by
  rw [rampTransition_of_mem_Ioo hx]; rcases hx with ⟨hax, hxb⟩
  have hba : b - a ≠ 0 := by linarith
  have hab : a - b ≠ 0 := by linarith
  field_simp [hba, hab]; ring

/-- Repaired three-subdomain piecewise-linear ramp weight functions, where the third branch uses
`x_right (i - 1) < x ∧ x < x_left i`. -/
noncomputable def dd3Weight (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  if x_left i ≤ x ∧ x ≤ x_right i then 1
  else if h2 : ∃ hi : (i : ℕ) + 1 < 3, x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ then
    (x - x_left ⟨(i : ℕ) + 1, h2.1⟩) / (x_right i - x_left ⟨(i : ℕ) + 1, h2.1⟩)
  else if h3 : ∃ hi : 0 < (i : ℕ), x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i then
    (x - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩) /
      (x_left i - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩)
  else 0

lemma dd3Weight_def (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    dd3Weight x_left x_right i x =
      if x_left i ≤ x ∧ x ≤ x_right i then 1
      else if h2 : ∃ hi : (i : ℕ) + 1 < 3, x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ then
        (x - x_left ⟨(i : ℕ) + 1, h2.1⟩) / (x_right i - x_left ⟨(i : ℕ) + 1, h2.1⟩)
      else if h3 : ∃ hi : 0 < (i : ℕ), x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i then
        (x - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩) /
          (x_left i - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩)
      else 0 := by rfl

/-- Explicit branch characterization of `dd3Weight` on the first subdomain (`i = 0`). -/
lemma dd3Weight_zero_apply (x_left x_right : Fin 3 → ℝ) (x : ℝ) :
    dd3Weight x_left x_right 0 x =
      if x_left 0 ≤ x ∧ x ≤ x_right 0 then 1
      else if x_right 0 < x ∧ x < x_left 1 then (x - x_left 1) / (x_right 0 - x_left 1)
      else 0 := by
  rw [dd3Weight_def]
  by_cases h1 : x_left 0 ≤ x ∧ x ≤ x_right 0
  · split_ifs; rfl
  · by_cases h2 : x_right 0 < x ∧ x < x_left 1
    · have h2e : ∃ hi : ((0 : Fin 3) : ℕ) + 1 < 3,
          x_right 0 < x ∧ x < x_left ⟨((0 : Fin 3) : ℕ) + 1, hi⟩ := ⟨by decide, h2⟩
      split_ifs; rfl
    · have h2e : ¬ ∃ hi : ((0 : Fin 3) : ℕ) + 1 < 3,
          x_right 0 < x ∧ x < x_left ⟨((0 : Fin 3) : ℕ) + 1, hi⟩ := fun ⟨_, h⟩ ↦ h2 h
      have h3e : ¬ ∃ hi : 0 < ((0 : Fin 3) : ℕ),
          x_right ⟨((0 : Fin 3) : ℕ) - 1, by omega⟩ < x ∧ x < x_left 0 :=
        fun ⟨h, _⟩ ↦ absurd h (by decide)
      split_ifs; rfl

/-- Explicit branch characterization of `dd3Weight` on the middle subdomain (`i = 1`). -/
lemma dd3Weight_one_apply (x_left x_right : Fin 3 → ℝ) (x : ℝ) :
    dd3Weight x_left x_right 1 x =
      if x_left 1 ≤ x ∧ x ≤ x_right 1 then 1
      else if x_right 1 < x ∧ x < x_left 2 then (x - x_left 2) / (x_right 1 - x_left 2)
      else if x_right 0 < x ∧ x < x_left 1 then (x - x_right 0) / (x_left 1 - x_right 0)
      else 0 := by
  rw [dd3Weight_def]
  by_cases h1 : x_left 1 ≤ x ∧ x ≤ x_right 1
  · split_ifs; rfl
  · by_cases h2 : x_right 1 < x ∧ x < x_left 2
    · have h2e : ∃ hi : ((1 : Fin 3) : ℕ) + 1 < 3,
          x_right 1 < x ∧ x < x_left ⟨((1 : Fin 3) : ℕ) + 1, hi⟩ := ⟨by decide, h2⟩
      split_ifs; rfl
    · have h2e : ¬ ∃ hi : ((1 : Fin 3) : ℕ) + 1 < 3,
          x_right 1 < x ∧ x < x_left ⟨((1 : Fin 3) : ℕ) + 1, hi⟩ := fun ⟨_, h⟩ ↦ h2 h
      by_cases h3 : x_right 0 < x ∧ x < x_left 1
      · have h3e : ∃ hi : 0 < ((1 : Fin 3) : ℕ),
            x_right ⟨((1 : Fin 3) : ℕ) - 1, by omega⟩ < x ∧ x < x_left 1 := ⟨by decide, h3⟩
        split_ifs; rfl
      · have h3e : ¬ ∃ hi : 0 < ((1 : Fin 3) : ℕ),
            x_right ⟨((1 : Fin 3) : ℕ) - 1, by omega⟩ < x ∧ x < x_left 1 := fun ⟨_, h⟩ ↦ h3 h
        split_ifs; rfl

/-- Explicit branch characterization of `dd3Weight` on the third subdomain (`i = 2`). -/
lemma dd3Weight_two_apply (x_left x_right : Fin 3 → ℝ) (x : ℝ) :
    dd3Weight x_left x_right 2 x =
      if x_left 2 ≤ x ∧ x ≤ x_right 2 then 1
      else if x_right 1 < x ∧ x < x_left 2 then (x - x_right 1) / (x_left 2 - x_right 1)
      else 0 := by
  rw [dd3Weight_def]
  by_cases h1 : x_left 2 ≤ x ∧ x ≤ x_right 2
  · split_ifs; rfl
  · have h2e : ¬ ∃ hi : ((2 : Fin 3) : ℕ) + 1 < 3,
        x_right 2 < x ∧ x < x_left ⟨((2 : Fin 3) : ℕ) + 1, hi⟩ := fun ⟨h, _⟩ ↦ absurd h (by decide)
    by_cases h3 : x_right 1 < x ∧ x < x_left 2
    · have h3e : ∃ hi : 0 < ((2 : Fin 3) : ℕ),
          x_right ⟨((2 : Fin 3) : ℕ) - 1, by omega⟩ < x ∧ x < x_left 2 := ⟨by decide, h3⟩
      split_ifs; rfl
    · have h3e : ¬ ∃ hi : 0 < ((2 : Fin 3) : ℕ),
          x_right ⟨((2 : Fin 3) : ℕ) - 1, by omega⟩ < x ∧ x < x_left 2 := fun ⟨_, h⟩ ↦ h3 h
      split_ifs; rfl

/-! ### Part 4: General `(m + 2)`-Subdomain Chain and `2π`-Periodic Annular Extensions -/

/-- General piecewise-linear ramp weight function for a linear chain of `m + 2` overlapping
subdomains delimited by interior intervals `[x_left i, x_right i]`. -/
noncomputable def ddChainWeight {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) (x : ℝ) : ℝ :=
  if x_left i ≤ x ∧ x ≤ x_right i then 1
  else if h2 : ∃ hi : (i : ℕ) + 1 < m + 2, x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ then
    (x - x_left ⟨(i : ℕ) + 1, h2.1⟩) / (x_right i - x_left ⟨(i : ℕ) + 1, h2.1⟩)
  else if h3 : ∃ hi : 0 < (i : ℕ), x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i then
    (x - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩) /
      (x_left i - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩)
  else 0

lemma ddChainWeight_def {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) (x : ℝ) :
    ddChainWeight x_left x_right i x =
      if x_left i ≤ x ∧ x ≤ x_right i then 1
      else if h2 : ∃ hi : (i : ℕ) + 1 < m + 2, x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ then
        (x - x_left ⟨(i : ℕ) + 1, h2.1⟩) / (x_right i - x_left ⟨(i : ℕ) + 1, h2.1⟩)
      else if h3 : ∃ hi : 0 < (i : ℕ), x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i then
        (x - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩) /
          (x_left i - x_right ⟨(i : ℕ) - 1, by have := h3.1; omega⟩)
      else 0 := by rfl

/-- `dd3Weight` coincides with the `m = 1` (`m + 2 = 3`) instance of `ddChainWeight`. -/
lemma dd3Weight_eq_ddChainWeight (x_left x_right : Fin 3 → ℝ) :
    dd3Weight x_left x_right = ddChainWeight (m := 1) x_left x_right := by rfl

/-- Every `ddChainWeight` value lies in `[0, 1]`. -/
theorem ddChainWeight_mem_Icc {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) (x : ℝ) :
    0 ≤ ddChainWeight x_left x_right i x ∧ ddChainWeight x_left x_right i x ≤ 1 := by
  rw [ddChainWeight_def]
  split_ifs with h1 h2 h3
  · exact ⟨by norm_num, le_refl 1⟩
  · rcases h2 with ⟨_, hrx, hxl⟩
    exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
      (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  · rcases h3 with ⟨_, hrx, hxl⟩
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · exact ⟨le_refl 0, by norm_num⟩

lemma ddChainWeight_nonneg {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) (x : ℝ) : 0 ≤ ddChainWeight x_left x_right i x :=
  (ddChainWeight_mem_Icc x_left x_right i x).1

lemma ddChainWeight_le_one {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) (x : ℝ) : ddChainWeight x_left x_right i x ≤ 1 :=
  (ddChainWeight_mem_Icc x_left x_right i x).2

private lemma chain_right_lt_left_of_lt {m : ℕ} {x_left x_right : Fin (m + 2) → ℝ}
    (h_int : ∀ i : Fin (m + 2), x_left i ≤ x_right i)
    (h_gap : ∀ j : Fin (m + 1), x_right j.castSucc < x_left j.succ) :
    ∀ {i j : Fin (m + 2)}, i < j → x_right i < x_left j := by
  suffices ∀ (d : ℕ) (i j : Fin (m + 2)), (j : ℕ) = (i : ℕ) + d + 1 → x_right i < x_left j by
    intro i j hij
    exact this ((j : ℕ) - (i : ℕ) - 1) i j (by have : (i : ℕ) < (j : ℕ) := hij; omega)
  intro d; induction d with
  | zero =>
    intro i j hji
    let k : Fin (m + 1) := ⟨(i : ℕ), by have := j.isLt; omega⟩
    have hik : i = k.castSucc := Fin.ext rfl
    have hjk : j = k.succ := Fin.ext (by simp [k, hji])
    rw [hik, hjk]; exact h_gap k
  | succ d ih =>
    intro i j hji
    let mid : Fin (m + 2) := ⟨(i : ℕ) + d + 1, by have := j.isLt; omega⟩
    have h1 : x_right i < x_left mid := ih i mid rfl
    have h2 : x_left mid ≤ x_right mid := h_int mid
    let k : Fin (m + 1) := ⟨(mid : ℕ), by have := j.isLt; simp [mid]; omega⟩
    have hmk : mid = k.castSucc := Fin.ext rfl
    have hjk : j = k.succ := Fin.ext (by simp [k, mid]; omega)
    have h3 : x_right mid < x_left j := by rw [hmk, hjk]; exact h_gap k
    linarith

private noncomputable def chainCumulative {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1
  else if hk : k ≤ m + 1 then
    rampTransition (x_right ⟨k - 1, by omega⟩) (x_left ⟨k, by omega⟩) x
  else 0

private lemma chainCumulative_continuous {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ) (k : ℕ) :
    Continuous (chainCumulative x_left x_right k) := by
  unfold chainCumulative; split_ifs
  · exact continuous_const
  · exact rampTransition_continuous _ _
  · exact continuous_const

private lemma chainCumulative_of_pos {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    {k : ℕ} (hk0 : 0 < k) (hkm : k ≤ m + 1) (x : ℝ) :
    chainCumulative x_left x_right k x =
      rampTransition (x_right ⟨k - 1, by omega⟩) (x_left ⟨k, by omega⟩) x := by
  unfold chainCumulative
  have hne : ¬ k = 0 := by omega
  split_ifs; rfl

private lemma ddChainWeight_eq_sub_chainCumulative {m : ℕ} {x_left x_right : Fin (m + 2) → ℝ}
    (h_int : ∀ i : Fin (m + 2), x_left i ≤ x_right i)
    (h_gap : ∀ j : Fin (m + 1), x_right j.castSucc < x_left j.succ)
    (i : Fin (m + 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (x_left 0) (x_right (Fin.last (m + 1)))) :
    ddChainWeight x_left x_right i x =
      chainCumulative x_left x_right (i : ℕ) x -
        chainCumulative x_left x_right ((i : ℕ) + 1) x := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hi_lt : (i : ℕ) < m + 2 := i.isLt
  have hgap_at : ∀ {k : ℕ} (hk1 : 0 < k) (hk2 : k < m + 2),
      x_right ⟨k - 1, by omega⟩ < x_left ⟨k, hk2⟩ := fun {k} hk1 hk2 ↦ by
    let j : Fin (m + 1) := ⟨k - 1, by omega⟩
    have hjc : (⟨k - 1, by omega⟩ : Fin (m + 2)) = j.castSucc := Fin.ext rfl
    have hjs : (⟨k, hk2⟩ : Fin (m + 2)) = j.succ := Fin.ext (by simp [j]; omega)
    rw [hjc, hjs]; exact h_gap j
  by_cases h_in : x_left i ≤ x ∧ x ≤ x_right i
  · have hL : chainCumulative x_left x_right (i : ℕ) x = 1 := by
      by_cases hi0 : (i : ℕ) = 0
      · simp [chainCumulative, hi0]
      · rw [chainCumulative_of_pos x_left x_right (Nat.pos_of_ne_zero hi0) (by omega)]
        exact rampTransition_of_ge (hgap_at (Nat.pos_of_ne_zero hi0) hi_lt) h_in.1
    have hR : chainCumulative x_left x_right ((i : ℕ) + 1) x = 0 := by
      by_cases hik : (i : ℕ) + 1 ≤ m + 1
      · rw [chainCumulative_of_pos x_left x_right (Nat.succ_pos _) hik]
        exact rampTransition_of_le (hgap_at (Nat.succ_pos _) (by omega)) h_in.2
      · simp [chainCumulative, hik]
    rw [hL, hR, sub_zero, ddChainWeight_def]; split_ifs; rfl
  · have h_out : x < x_left i ∨ x_right i < x := by
      by_contra h; push Not at h; exact h_in ⟨h.1, h.2⟩
    rcases h_out with h_lt | h_gt
    · have hi_pos : 0 < (i : ℕ) := by
        by_contra hi0
        have hi_eq : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [hi_eq] at h_lt; linarith
      have hR : chainCumulative x_left x_right ((i : ℕ) + 1) x = 0 := by
        by_cases hik : (i : ℕ) + 1 ≤ m + 1
        · rw [chainCumulative_of_pos x_left x_right (Nat.succ_pos _) hik]
          refine rampTransition_of_le (hgap_at (Nat.succ_pos _) (by omega)) ?_
          change x ≤ x_right i; linarith [h_int i]
        · simp [chainCumulative, hik]
      have hL_eq : chainCumulative x_left x_right (i : ℕ) x =
          rampTransition (x_right ⟨(i : ℕ) - 1, by omega⟩) (x_left i) x :=
        chainCumulative_of_pos x_left x_right hi_pos (by omega) x
      have h_no2 : ¬ ∃ hi : (i : ℕ) + 1 < m + 2,
          x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ := fun ⟨_, hrx, _⟩ ↦ by linarith [h_int i]
      rw [hR, sub_zero, hL_eq, ddChainWeight_def]
      by_cases hrx : x_right ⟨(i : ℕ) - 1, by omega⟩ < x
      · have h3e : ∃ hi : 0 < (i : ℕ),
            x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i := ⟨hi_pos, hrx, h_lt⟩
        split_ifs; exact (rampTransition_of_mem_Ioo ⟨hrx, h_lt⟩).symm
      · have h3e : ¬ ∃ hi : 0 < (i : ℕ),
            x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i := fun ⟨_, hr, _⟩ ↦ hrx hr
        split_ifs; exact (rampTransition_of_le (hgap_at hi_pos hi_lt) (le_of_not_gt hrx)).symm
    · have him : (i : ℕ) + 1 < m + 2 := by
        by_contra hlast
        have hi_eq : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
        rw [hi_eq] at h_gt; linarith
      have hL : chainCumulative x_left x_right (i : ℕ) x = 1 := by
        by_cases hi0 : (i : ℕ) = 0
        · simp [chainCumulative, hi0]
        · rw [chainCumulative_of_pos x_left x_right (Nat.pos_of_ne_zero hi0) (by omega)]
          refine rampTransition_of_ge (hgap_at (Nat.pos_of_ne_zero hi0) hi_lt) ?_
          change x_left i ≤ x; linarith [h_int i]
      have hR_eq : chainCumulative x_left x_right ((i : ℕ) + 1) x =
          rampTransition (x_right i) (x_left ⟨(i : ℕ) + 1, him⟩) x :=
        chainCumulative_of_pos x_left x_right (Nat.succ_pos _) (by omega) x
      have h_no3 : ¬ ∃ hi : 0 < (i : ℕ),
          x_right ⟨(i : ℕ) - 1, by omega⟩ < x ∧ x < x_left i :=
        fun ⟨_, _, hxl⟩ ↦ by linarith [h_int i]
      rw [hL, hR_eq, ddChainWeight_def]
      by_cases hxl : x < x_left ⟨(i : ℕ) + 1, him⟩
      · have h2e : ∃ hi : (i : ℕ) + 1 < m + 2,
            x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ := ⟨him, h_gt, hxl⟩
        split_ifs; exact (one_sub_rampTransition_of_mem_Ioo ⟨h_gt, hxl⟩).symm
      · have h2e : ¬ ∃ hi : (i : ℕ) + 1 < m + 2,
            x_right i < x ∧ x < x_left ⟨(i : ℕ) + 1, hi⟩ := fun ⟨_, _, hl⟩ ↦ hxl hl
        split_ifs
        have hrt : rampTransition (x_right i) (x_left ⟨(i : ℕ) + 1, him⟩) x = 1 :=
          rampTransition_of_ge (hgap_at (k := (i : ℕ) + 1) (Nat.succ_pos _) him) (le_of_not_gt hxl)
        rw [hrt, sub_self]

/-- On the `i`-th interior `[x_left i, x_right i]`, `ddChainWeight x_left x_right i x = 1`. -/
theorem ddChainWeight_of_mem_interior {m : ℕ} (x_left x_right : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) {x : ℝ} (hx : x ∈ Set.Icc (x_left i) (x_right i)) :
    ddChainWeight x_left x_right i x = 1 := by
  simp [ddChainWeight_def, hx.1, hx.2]

/-- Along an ordered `(m + 2)`-subdomain chain, every weight function `ddChainWeight` is
continuous on the full computational domain `[x_left 0, x_right (Fin.last (m + 1))]`. -/
theorem ddChainWeight_continuousOn {m : ℕ} {x_left x_right : Fin (m + 2) → ℝ}
    (h_int : ∀ i : Fin (m + 2), x_left i ≤ x_right i)
    (h_gap : ∀ j : Fin (m + 1), x_right j.castSucc < x_left j.succ) (i : Fin (m + 2)) :
    ContinuousOn (ddChainWeight x_left x_right i)
      (Set.Icc (x_left 0) (x_right (Fin.last (m + 1)))) :=
  ((chainCumulative_continuous x_left x_right (i : ℕ)).sub
    (chainCumulative_continuous x_left x_right ((i : ℕ) + 1))).continuousOn.congr
      fun _ hx ↦ ddChainWeight_eq_sub_chainCumulative h_int h_gap i hx

/-- Exact partition of unity for a general chain of `m + 2` overlapping subdomains: throughout
`[x_left 0, x_right (Fin.last (m + 1))]`, the weights sum identically to `1`. -/
theorem ddChainWeight_sum_eq_one {m : ℕ} {x_left x_right : Fin (m + 2) → ℝ}
    (h_int : ∀ i : Fin (m + 2), x_left i ≤ x_right i)
    (h_gap : ∀ j : Fin (m + 1), x_right j.castSucc < x_left j.succ)
    {x : ℝ} (hx : x ∈ Set.Icc (x_left 0) (x_right (Fin.last (m + 1)))) :
    ∑ i : Fin (m + 2), ddChainWeight x_left x_right i x = 1 := by
  simp_rw [fun i ↦ ddChainWeight_eq_sub_chainCumulative h_int h_gap i hx]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ chainCumulative x_left x_right k x - chainCumulative x_left x_right (k + 1) x)
    (m + 2), Finset.sum_range_sub' (fun k ↦ chainCumulative x_left x_right k x) (m + 2)]
  simp [chainCumulative]

/-- Along an ordered `(m + 2)`-subdomain chain, if `x` lies in `[x_left i, x_right i]`, every other
subdomain weight `j ≠ i` vanishes at `x`. -/
theorem ddChainWeight_eq_zero_of_mem_other_interior {m : ℕ} {x_left x_right : Fin (m + 2) → ℝ}
    (h_int : ∀ k : Fin (m + 2), x_left k ≤ x_right k)
    (h_gap : ∀ k : Fin (m + 1), x_right k.castSucc < x_left k.succ)
    {i j : Fin (m + 2)} {x : ℝ} (hx : x ∈ Set.Icc (x_left i) (x_right i)) (hji : j ≠ i) :
    ddChainWeight x_left x_right j x = 0 := by
  have hx0 : x_left 0 ≤ x_left i := by
    rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
    · exact le_refl _
    · exact le_trans (h_int 0) (chain_right_lt_left_of_lt h_int h_gap hlt).le
  have hxm : x_right i ≤ x_right (Fin.last (m + 1)) := by
    rcases lt_or_eq_of_le (Fin.le_last i) with hlt | rfl
    · exact le_trans (chain_right_lt_left_of_lt h_int h_gap hlt).le (h_int _)
    · exact le_refl _
  have hsum := ddChainWeight_sum_eq_one h_int h_gap ⟨le_trans hx0 hx.1, le_trans hx.2 hxm⟩
  have hi1 := ddChainWeight_of_mem_interior x_left x_right i hx
  have herase : ∑ k ∈ Finset.univ.erase i, ddChainWeight x_left x_right k x = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k ↦ ddChainWeight x_left x_right k x) (Finset.mem_univ i)
    linarith
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    ddChainWeight_nonneg x_left x_right k x).mp herase j hmem

/-- Discrete grid reconstruction along an arbitrary `(m + 2)`-subdomain chain recovers any global
vector `q` when subdomain evaluations match `q` and grid supports lie inside `S i`. -/
theorem reconstructFullDomain_ddChainWeight_eq {m n : ℕ}
    {x_left x_right : Fin (m + 2) → ℝ}
    (h_int : ∀ i : Fin (m + 2), x_left i ≤ x_right i)
    (h_gap : ∀ j : Fin (m + 1), x_right j.castSucc < x_left j.succ)
    (grid : Fin n → ℝ)
    (h_grid : ∀ a : Fin n, grid a ∈ Set.Icc (x_left 0) (x_right (Fin.last (m + 1))))
    (S : Fin (m + 2) → Finset (Fin n))
    (h_supp : ∀ (i : Fin (m + 2)) (a : Fin n),
      ddChainWeight x_left x_right i (grid a) ≠ 0 → a ∈ S i)
    (q_sub : ∀ i : Fin (m + 2), {a : Fin n // a ∈ S i} → ℝ) (q : Fin n → ℝ)
    (h_cons : ∀ (i : Fin (m + 2)) (a : Fin n) (ha : a ∈ S i), q_sub i ⟨a, ha⟩ = q a) :
    reconstructFullDomain S (fun i a ↦ ddChainWeight x_left x_right i (grid a)) q_sub = q :=
  reconstructFullDomain_eq_of_partitionOfUnity S _ q_sub q h_supp
    (fun a ↦ ddChainWeight_sum_eq_one h_int h_gap (h_grid a)) h_cons

/-! #### Consequences for the Repaired Three-Subdomain Weights `dd3Weight` -/

/-- Every `dd3Weight` value lies in `[0, 1]`. -/
theorem dd3Weight_mem_Icc (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    0 ≤ dd3Weight x_left x_right i x ∧ dd3Weight x_left x_right i x ≤ 1 :=
  ddChainWeight_mem_Icc (m := 1) x_left x_right i x

lemma dd3Weight_nonneg (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    0 ≤ dd3Weight x_left x_right i x := (dd3Weight_mem_Icc x_left x_right i x).1

lemma dd3Weight_le_one (x_left x_right : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    dd3Weight x_left x_right i x ≤ 1 := (dd3Weight_mem_Icc x_left x_right i x).2

private lemma dd3_chain_hyps {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2) :
    (∀ i : Fin 3, x_left i ≤ x_right i) ∧
      (∀ j : Fin 2, x_right j.castSucc < x_left j.succ) := by
  rcases h_ord with ⟨h0, h01, h1, h12, h2⟩
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun j ↦ ?_⟩
  fin_cases j <;> assumption

/-- On each subdomain interior `[x_left i, x_right i]`, `dd3Weight` equals `1`. -/
theorem dd3Weight_of_mem_interior (x_left x_right : Fin 3 → ℝ) (i : Fin 3) {x : ℝ}
    (hx : x ∈ Set.Icc (x_left i) (x_right i)) : dd3Weight x_left x_right i x = 1 :=
  ddChainWeight_of_mem_interior (m := 1) x_left x_right i hx

/-- Under ordered three-subdomain bounds, if `x ∈ [x_left i, x_right i]`, then `dd3Weight` vanishes
for every `j ≠ i`. -/
theorem dd3Weight_eq_zero_of_mem_other_interior {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2)
    {i j : Fin 3} {x : ℝ} (hx : x ∈ Set.Icc (x_left i) (x_right i)) (hji : j ≠ i) :
    dd3Weight x_left x_right j x = 0 :=
  ddChainWeight_eq_zero_of_mem_other_interior (m := 1)
    (dd3_chain_hyps h_ord).1 (dd3_chain_hyps h_ord).2 hx hji

/-- Support containment for `dd3Weight` on the first subdomain (`i = 0`). -/
theorem dd3Weight_support_zero {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2)
    {x : ℝ} (hne : dd3Weight x_left x_right 0 x ≠ 0) : x ∈ Set.Icc (x_left 0) (x_left 1) := by
  rcases h_ord with ⟨h0, h01, _, _, _⟩; rw [dd3Weight_zero_apply] at hne
  split_ifs at hne with ha hb
  · exact ⟨ha.1, by linarith [ha.2]⟩
  · exact ⟨by linarith [hb.1], hb.2.le⟩
  · exact absurd rfl hne

/-- Support containment for `dd3Weight` on the middle subdomain (`i = 1`). -/
theorem dd3Weight_support_one {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2)
    {x : ℝ} (hne : dd3Weight x_left x_right 1 x ≠ 0) : x ∈ Set.Icc (x_right 0) (x_left 2) := by
  rcases h_ord with ⟨_, h01, h1, h12, _⟩; rw [dd3Weight_one_apply] at hne
  split_ifs at hne with ha hb hc
  · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · exact ⟨by linarith [hb.1], hb.2.le⟩
  · exact ⟨hc.1.le, by linarith [hc.2]⟩
  · exact absurd rfl hne

/-- Support containment for `dd3Weight` on the third subdomain (`i = 2`). -/
theorem dd3Weight_support_two {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2)
    {x : ℝ} (hne : dd3Weight x_left x_right 2 x ≠ 0) : x ∈ Set.Icc (x_right 1) (x_right 2) := by
  rcases h_ord with ⟨_, _, _, h12, h2⟩; rw [dd3Weight_two_apply] at hne
  split_ifs at hne with ha hb
  · exact ⟨by linarith [ha.1], ha.2⟩
  · exact ⟨hb.1.le, by linarith [hb.2]⟩
  · exact absurd rfl hne

/-- Under ordered three-subdomain bounds, every repaired weight `dd3Weight x_left x_right i` is
continuous on `[x_left 0, x_right 2]`. -/
theorem dd3Weight_continuousOn {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2) (i : Fin 3) :
    ContinuousOn (dd3Weight x_left x_right i) (Set.Icc (x_left 0) (x_right 2)) :=
  ddChainWeight_continuousOn (m := 1) (dd3_chain_hyps h_ord).1 (dd3_chain_hyps h_ord).2 i

/-- Under ordered three-subdomain bounds, the repaired weights form an exact partition of unity on
`[x_left 0, x_right 2]`. -/
theorem dd3Weight_sum_eq_one {x_left x_right : Fin 3 → ℝ}
    (h_ord : x_left 0 ≤ x_right 0 ∧ x_right 0 < x_left 1 ∧
      x_left 1 ≤ x_right 1 ∧ x_right 1 < x_left 2 ∧ x_left 2 ≤ x_right 2)
    {x : ℝ} (hx : x ∈ Set.Icc (x_left 0) (x_right 2)) :
    ∑ i : Fin 3, dd3Weight x_left x_right i x = 1 :=
  ddChainWeight_sum_eq_one (m := 1) (dd3_chain_hyps h_ord).1 (dd3_chain_hyps h_ord).2 hx

/-- Discrete weight vectors obtained by evaluating `dd3Weight` on `dampedWaveGrid`. -/
noncomputable def dampedWaveWeight (i : Fin 3) : Fin 5 → ℝ :=
  fun a ↦ dd3Weight dampedWaveLeft dampedWaveRight i (dampedWaveGrid a)
@[simp, grind =] lemma dampedWaveWeight_apply (i : Fin 3) (a : Fin 5) :
    dampedWaveWeight i a = dd3Weight dampedWaveLeft dampedWaveRight i (dampedWaveGrid a) := by rfl

/-- Full-domain reconstruction with the repaired weights `dd3Weight` recovers `dampedWaveVec`
identically at every grid point. -/
theorem reconstruct_dampedWave_eq :
    reconstructFullDomain dampedWaveSubdomain dampedWaveWeight dampedWaveSub = dampedWaveVec := by
  have h_ord : dampedWaveLeft 0 ≤ dampedWaveRight 0 ∧ dampedWaveRight 0 < dampedWaveLeft 1 ∧
      dampedWaveLeft 1 ≤ dampedWaveRight 1 ∧ dampedWaveRight 1 < dampedWaveLeft 2 ∧
      dampedWaveLeft 2 ≤ dampedWaveRight 2 := by simp [dampedWaveLeft, dampedWaveRight]; norm_num
  refine reconstructFullDomain_eq_of_partitionOfUnity
    dampedWaveSubdomain dampedWaveWeight dampedWaveSub dampedWaveVec ?_ ?_ fun _ _ _ ↦ rfl
  · intro i a hne; fin_cases i
    · exact (mem_dampedWaveSubdomain_zero_iff a).mpr
        (by simpa [dampedWaveLeft] using dd3Weight_support_zero h_ord hne)
    · exact (mem_dampedWaveSubdomain_one_iff a).mpr
        (by simpa [dampedWaveRight, dampedWaveLeft] using dd3Weight_support_one h_ord hne)
    · exact (mem_dampedWaveSubdomain_two_iff a).mpr
        (by simpa [dampedWaveRight] using dd3Weight_support_two h_ord hne)
  · intro a; refine dd3Weight_sum_eq_one h_ord ?_
    fin_cases a <;> simp [dampedWaveGrid, dampedWaveLeft, dampedWaveRight] <;> norm_num

/-! #### `2π`-Periodic Annular Partition of Unity and Quotient Lift to `AddCircle (2 * Real.pi)` -/

/-- Equal angular pitch `2π / (m + 2)` of each sector in an `(m + 2)`-sector annular split. -/
noncomputable def sectorPitch (m : ℕ) : ℝ := 2 * Real.pi / ((m : ℝ) + 2)
lemma sectorPitch_def (m : ℕ) : sectorPitch m = 2 * Real.pi / ((m : ℝ) + 2) := by rfl
lemma sectorPitch_pos (m : ℕ) : 0 < sectorPitch m := div_pos Real.two_pi_pos (by positivity)

lemma sectorPitch_le_pi (m : ℕ) : sectorPitch m ≤ Real.pi := by
  rw [sectorPitch_def, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]

lemma mul_sectorPitch_eq_two_pi (m : ℕ) : ((m : ℝ) + 2) * sectorPitch m = 2 * Real.pi := by
  rw [sectorPitch_def, mul_div_cancel₀ _ (by positivity)]

/-- Center angle of sector `i`'s overlapping support `[i * L - δ, (i + 1) * L]`. -/
noncomputable def sectorCenter (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) : ℝ :=
  ((i : ℝ) + 1 / 2) * sectorPitch m - δ / 2
lemma sectorCenter_def (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    sectorCenter m δ i = ((i : ℝ) + 1 / 2) * sectorPitch m - δ / 2 := by rfl

/-- Symmetric `2π`-periodic angular distance to `2πℤ` in `[0, π]`. -/
noncomputable def circleDist2Pi (u : ℝ) : ℝ :=
  min (toIcoMod Real.two_pi_pos 0 u) (2 * Real.pi - toIcoMod Real.two_pi_pos 0 u)
lemma circleDist2Pi_def (u : ℝ) :
    circleDist2Pi u =
      min (toIcoMod Real.two_pi_pos 0 u) (2 * Real.pi - toIcoMod Real.two_pi_pos 0 u) := by rfl

/-- `circleDist2Pi` is `2π`-periodic on `ℝ`. -/
theorem circleDist2Pi_periodic : Function.Periodic circleDist2Pi (2 * Real.pi) :=
  fun u ↦ by simp [circleDist2Pi_def, toIcoMod_periodic 0 Real.two_pi_pos u]

/-- `circleDist2Pi` is nonnegative everywhere. -/
lemma circleDist2Pi_nonneg (u : ℝ) : 0 ≤ circleDist2Pi u := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 u
  rw [zero_add] at hmem; rw [circleDist2Pi_def]
  exact le_min hmem.1 (by linarith [hmem.2])

/-- `circleDist2Pi` is bounded above by `π`. -/
lemma circleDist2Pi_le_pi (u : ℝ) : circleDist2Pi u ≤ Real.pi := by
  rw [circleDist2Pi_def]
  by_cases h : toIcoMod Real.two_pi_pos 0 u ≤ Real.pi
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

/-- `circleDist2Pi` is globally continuous on `ℝ` (proved by factoring through `AddCircle (2π)`). -/
theorem circleDist2Pi_continuous : Continuous circleDist2Pi := by
  let g : ℝ → ℝ := fun r ↦ min r (2 * Real.pi - r)
  have hg_end : g 0 = g (2 * Real.pi) := by
    simp [g, min_eq_left Real.two_pi_pos.le, min_eq_right Real.two_pi_pos.le]
  have hg_cont : Continuous g := continuous_id.min (continuous_const.sub continuous_id)
  have hlift : Continuous (AddCircle.liftIco (hp := ⟨Real.two_pi_pos⟩) (2 * Real.pi) 0 g) :=
    AddCircle.liftIco_zero_continuous (hp := ⟨Real.two_pi_pos⟩) hg_end hg_cont.continuousOn
  have hcomp : Continuous (fun u : ℝ ↦
      AddCircle.liftIco (hp := ⟨Real.two_pi_pos⟩) (2 * Real.pi) 0 g
        (u : AddCircle (2 * Real.pi))) :=
    hlift.comp (AddCircle.continuous_mk' (2 * Real.pi))
  refine hcomp.congr fun u ↦ ?_
  have hmod_mem : toIcoMod Real.two_pi_pos 0 u ∈ Set.Ico 0 (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 u
  have hcoe : ((toIcoMod Real.two_pi_pos 0 u : ℝ) : AddCircle (2 * Real.pi)) =
      (u : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.eq_iff_sub_mem, toIcoMod_sub_self]
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  rw [← hcoe]
  exact AddCircle.liftIco_zero_coe_apply (hp := ⟨Real.two_pi_pos⟩) hmod_mem

/-- On `[-π, π]`, `circleDist2Pi u` coincides with `|u|`. -/
lemma circleDist2Pi_eq_abs {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi) :
    circleDist2Pi u = |u| := by
  rcases hu with ⟨hlo, hhi⟩
  by_cases h0 : 0 ≤ u
  · have hmem : u ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨h0, by linarith [Real.pi_pos]⟩
    rw [circleDist2Pi_def, (toIcoMod_eq_self Real.two_pi_pos).mpr hmem, abs_of_nonneg h0]
    exact min_eq_left (by linarith)
  · push Not at h0
    have hmem : u + 2 * Real.pi ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [← circleDist2Pi_periodic u, circleDist2Pi_def,
      (toIcoMod_eq_self Real.two_pi_pos).mpr hmem, abs_of_neg h0]
    have h2 : 2 * Real.pi - (u + 2 * Real.pi) = -u := by ring
    rw [h2]; exact min_eq_right (by linarith)

private lemma le_circleDist2Pi_of_mem_Icc {u r : ℝ} (hr0 : 0 < r)
    (hu : u ∈ Set.Icc r (2 * Real.pi - r)) : r ≤ circleDist2Pi u := by
  rcases hu with ⟨h1, h2⟩
  have hmem : u ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨by linarith, by linarith⟩
  rw [circleDist2Pi_def, (toIcoMod_eq_self Real.two_pi_pos).mpr hmem]
  exact le_min h1 (by linarith)

/-- `2π`-periodic trapezoidal partition-of-unity weight for sector `i : Fin (m + 2)` of an annular
domain with equal sector pitch `L = 2π / (m + 2)` and overlap angle `δ`. -/
noncomputable def ddPeriodicWeight (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) (θ : ℝ) : ℝ :=
  max 0 (min 1 (((sectorPitch m + δ) / 2 - circleDist2Pi (θ - sectorCenter m δ i)) / δ))

lemma ddPeriodicWeight_def (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) (θ : ℝ) :
    ddPeriodicWeight m δ i θ =
      max 0 (min 1 (((sectorPitch m + δ) / 2 - circleDist2Pi (θ - sectorCenter m δ i)) / δ)) := by
  rfl

/-- Every sector weight `ddPeriodicWeight m δ i` is `2π`-periodic on `ℝ`. -/
theorem ddPeriodicWeight_periodic (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    Function.Periodic (ddPeriodicWeight m δ i) (2 * Real.pi) :=
  (circleDist2Pi_periodic.sub_const (sectorCenter m δ i)).comp
    fun d ↦ max 0 (min 1 (((sectorPitch m + δ) / 2 - d) / δ))

/-- Every sector weight `ddPeriodicWeight m δ i` is continuous on all of `ℝ`. -/
theorem ddPeriodicWeight_continuous (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    Continuous (ddPeriodicWeight m δ i) := by
  unfold ddPeriodicWeight
  exact continuous_const.max (continuous_const.min
    ((continuous_const.sub
      (circleDist2Pi_continuous.comp (continuous_id.sub continuous_const))).div_const δ))

/-- Every sector weight `ddPeriodicWeight m δ i θ` lies in `[0, 1]`. -/
theorem ddPeriodicWeight_mem_Icc (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) (θ : ℝ) :
    0 ≤ ddPeriodicWeight m δ i θ ∧ ddPeriodicWeight m δ i θ ≤ 1 := by
  rw [ddPeriodicWeight_def]; exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩

lemma ddPeriodicWeight_nonneg (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) (θ : ℝ) :
    0 ≤ ddPeriodicWeight m δ i θ := (ddPeriodicWeight_mem_Icc m δ i θ).1
lemma ddPeriodicWeight_le_one (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) (θ : ℝ) :
    ddPeriodicWeight m δ i θ ≤ 1 := (ddPeriodicWeight_mem_Icc m δ i θ).2

/-- On sector `i`'s non-overlapping core `[i * L, (i + 1) * L - δ]` (of positive width `L - δ`),
`ddPeriodicWeight m δ i θ = 1`. -/
theorem ddPeriodicWeight_of_mem_core {m : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < sectorPitch m) (i : Fin (m + 2)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc ((i : ℝ) * sectorPitch m) (((i : ℝ) + 1) * sectorPitch m - δ)) :
    ddPeriodicWeight m δ i θ = 1 := by
  rcases hθ with ⟨hlo, hhi⟩
  have hL_le : sectorPitch m ≤ Real.pi := sectorPitch_le_pi m
  have hu_lo : -(sectorPitch m - δ) / 2 ≤ θ - sectorCenter m δ i := by
    rw [sectorCenter_def]; linarith
  have hu_hi : θ - sectorCenter m δ i ≤ (sectorPitch m - δ) / 2 := by
    rw [sectorCenter_def]; linarith
  have habs : |θ - sectorCenter m δ i| ≤ (sectorPitch m - δ) / 2 := abs_le.mpr ⟨by linarith, hu_hi⟩
  rw [ddPeriodicWeight_def, circleDist2Pi_eq_abs ⟨by linarith, by linarith⟩]
  rw [min_eq_left ((one_le_div hδ_pos).mpr (by linarith)), max_eq_right (by norm_num)]

/-- On sector `j`'s core `[j * L, (j + 1) * L - δ]`, all other sector weights `i ≠ j` vanish. -/
theorem ddPeriodicWeight_eq_zero_of_mem_other_core {m : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < sectorPitch m) {i j : Fin (m + 2)} {θ : ℝ}
    (hθ : θ ∈ Set.Icc ((j : ℝ) * sectorPitch m) (((j : ℝ) + 1) * sectorPitch m - δ))
    (hij : i ≠ j) :
    ddPeriodicWeight m δ i θ = 0 := by
  rcases hθ with ⟨hlo, hhi⟩
  have hL_pos : 0 < sectorPitch m := sectorPitch_pos m
  have hkL : ((m : ℝ) + 2) * sectorPitch m = 2 * Real.pi := mul_sectorPitch_eq_two_pi m
  have hr0 : 0 < (sectorPitch m + δ) / 2 := by linarith
  have hdist_ge : (sectorPitch m + δ) / 2 ≤ circleDist2Pi (θ - sectorCenter m δ i) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from hlt)
      have hj_ub : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hi_lb : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      refine le_circleDist2Pi_of_mem_Icc hr0 ⟨?_, ?_⟩ <;> (rw [sectorCenter_def]; nlinarith)
    · exact absurd rfl hij
    · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by
        exact_mod_cast (show (j : ℕ) + 1 ≤ (i : ℕ) from hgt)
      have hi_ub : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hj_lb : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      rw [← circleDist2Pi_periodic (θ - sectorCenter m δ i)]
      refine le_circleDist2Pi_of_mem_Icc hr0 ⟨?_, ?_⟩ <;> (rw [sectorCenter_def]; nlinarith)
  rw [ddPeriodicWeight_def]
  have hle0 : ((sectorPitch m + δ) / 2 - circleDist2Pi (θ - sectorCenter m δ i)) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
  rw [min_eq_right (by linarith), max_eq_left hle0]

/-- Exact `2π`-periodic partition of unity: for any `m : ℕ` (`m + 2 ≥ 2` sectors) and any overlap
angle `0 < δ < sectorPitch m`, the sector weights sum identically to `1` at every angle `θ : ℝ`. -/
theorem ddPeriodicWeight_sum_eq_one (m : ℕ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < sectorPitch m) (θ : ℝ) :
    ∑ i : Fin (m + 2), ddPeriodicWeight m δ i θ = 1 := by
  have hsum_per : Function.Periodic (fun t ↦ ∑ i : Fin (m + 2), ddPeriodicWeight m δ i t)
      (2 * Real.pi) := fun t ↦ by simp only [ddPeriodicWeight_periodic m δ _ t]
  suffices hIco : ∀ t ∈ Set.Ico 0 (2 * Real.pi),
      ∑ i : Fin (m + 2), ddPeriodicWeight m δ i t = 1 by
    let t := toIcoMod Real.two_pi_pos 0 θ
    have ht_mem : t ∈ Set.Ico 0 (2 * Real.pi) := by
      simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    have hθ_eq : t - (-toIcoDiv Real.two_pi_pos 0 θ) • (2 * Real.pi) = θ := by
      rw [← toIcoMod_sub_self Real.two_pi_pos 0 θ, sub_sub_cancel]
    rw [← hθ_eq, hsum_per.sub_zsmul_eq]; exact hIco t ht_mem
  intro t ⟨ht0, ht2pi⟩
  have hL_pos : 0 < sectorPitch m := sectorPitch_pos m
  have hL_le : sectorPitch m ≤ Real.pi := sectorPitch_le_pi m
  have hkL : ((m : ℝ) + 2) * sectorPitch m = 2 * Real.pi := mul_sectorPitch_eq_two_pi m
  have hdiv_nonneg : 0 ≤ t / sectorPitch m := div_nonneg ht0 hL_pos.le
  have hdiv_lt : t / sectorPitch m < (m : ℝ) + 2 := (div_lt_iff₀ hL_pos).mpr (by linarith)
  let j_nat : ℕ := ⌊t / sectorPitch m⌋₊
  have hj_lt : j_nat < m + 2 := by
    rw [← Nat.cast_lt (α := ℝ)]; push_cast
    exact lt_of_le_of_lt (Nat.floor_le hdiv_nonneg) hdiv_lt
  let j : Fin (m + 2) := ⟨j_nat, hj_lt⟩
  have hj_lo : (j : ℝ) * sectorPitch m ≤ t := (le_div_iff₀ hL_pos).mp (Nat.floor_le hdiv_nonneg)
  have hj_hi : t < ((j : ℝ) + 1) * sectorPitch m :=
    (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one _)
  by_cases hcore : t ≤ ((j : ℝ) + 1) * sectorPitch m - δ
  · rw [Finset.sum_eq_single j]
    · exact ddPeriodicWeight_of_mem_core hδ_pos hδ_lt j ⟨hj_lo, hcore⟩
    · intro i _ hij
      exact ddPeriodicWeight_eq_zero_of_mem_other_core hδ_pos hδ_lt ⟨hj_lo, hcore⟩ hij
    · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
  · push Not at hcore
    let j' : Fin (m + 2) := ⟨((j : ℕ) + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩
    have hjj' : j ≠ j' := by
      intro heq
      have hval : (j : ℕ) = ((j : ℕ) + 1) % (m + 2) := congr_arg Fin.val heq
      have hlt_j : (j : ℕ) < m + 2 := j.isLt
      by_cases hlast : (j : ℕ) + 1 = m + 2
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hw_j : ddPeriodicWeight m δ j t = (((j : ℝ) + 1) * sectorPitch m - t) / δ := by
      have hu_pos : 0 ≤ t - sectorCenter m δ j := by rw [sectorCenter_def]; linarith
      have hu_pi : t - sectorCenter m δ j ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by rw [sectorCenter_def]; linarith⟩
      rw [ddPeriodicWeight_def, circleDist2Pi_eq_abs hu_pi, abs_of_nonneg hu_pos]
      have hfrac : ((sectorPitch m + δ) / 2 - (t - sectorCenter m δ j)) / δ =
          (((j : ℝ) + 1) * sectorPitch m - t) / δ := by rw [sectorCenter_def]; ring
      rw [hfrac, min_eq_right ((div_le_one hδ_pos).mpr (by linarith)),
        max_eq_right (div_nonneg (by linarith) hδ_pos.le)]
    have hw_j' : ddPeriodicWeight m δ j' t = (t - (((j : ℝ) + 1) * sectorPitch m - δ)) / δ := by
      by_cases hwrap : (j : ℕ) + 1 < m + 2
      · have hj'_val : (j' : ℝ) = (j : ℝ) + 1 := by
          exact_mod_cast (Nat.mod_eq_of_lt hwrap : (j' : ℕ) = (j : ℕ) + 1)
        have hu_neg : t - sectorCenter m δ j' ≤ 0 := by rw [sectorCenter_def, hj'_val]; linarith
        have hu_pi : t - sectorCenter m δ j' ∈ Set.Icc (-Real.pi) Real.pi :=
          ⟨by rw [sectorCenter_def, hj'_val]; linarith, by linarith [Real.pi_pos]⟩
        rw [ddPeriodicWeight_def, circleDist2Pi_eq_abs hu_pi, abs_of_nonpos hu_neg]
        have hfrac : ((sectorPitch m + δ) / 2 - -(t - sectorCenter m δ j')) / δ =
            (t - (((j : ℝ) + 1) * sectorPitch m - δ)) / δ := by
          rw [sectorCenter_def, hj'_val]; ring
        rw [hfrac, min_eq_right ((div_le_one hδ_pos).mpr (by linarith)),
          max_eq_right (div_nonneg (by linarith) hδ_pos.le)]
      · have hj_eq : (j : ℕ) + 1 = m + 2 := by have := j.isLt; omega
        have hj_real : (j : ℝ) + 1 = (m : ℝ) + 2 := by exact_mod_cast hj_eq
        have hj'_zero : (j' : ℝ) = 0 := by
          have : (j' : ℕ) = 0 := by simp [j', hj_eq]
          exact_mod_cast this
        let u' := t - sectorCenter m δ j' - 2 * Real.pi
        have hu'_eq : circleDist2Pi (t - sectorCenter m δ j') = circleDist2Pi u' :=
          (circleDist2Pi_periodic.sub_eq _).symm
        have hu'_neg : u' ≤ 0 := by
          simp only [u', sectorCenter_def, hj'_zero, ← hkL, ← hj_real]; linarith
        have hu'_pi : u' ∈ Set.Icc (-Real.pi) Real.pi :=
          ⟨by simp only [u', sectorCenter_def, hj'_zero, ← hkL, ← hj_real]; linarith,
            by linarith [Real.pi_pos]⟩
        rw [ddPeriodicWeight_def, hu'_eq, circleDist2Pi_eq_abs hu'_pi, abs_of_nonpos hu'_neg]
        have hfrac : ((sectorPitch m + δ) / 2 - -u') / δ =
            (t - (((j : ℝ) + 1) * sectorPitch m - δ)) / δ := by
          simp only [u', sectorCenter_def, hj'_zero, ← hkL, ← hj_real]; ring
        rw [hfrac, min_eq_right ((div_le_one hδ_pos).mpr (by linarith)),
          max_eq_right (div_nonneg (by linarith) hδ_pos.le)]
    have hw_other : ∀ i : Fin (m + 2), i ≠ j → i ≠ j' → ddPeriodicWeight m δ i t = 0 := by
      intro i hij hij'
      have hr0 : 0 < (sectorPitch m + δ) / 2 := by linarith
      have hdist_ge : (sectorPitch m + δ) / 2 ≤ circleDist2Pi (t - sectorCenter m δ i) := by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hj_le_im : (j : ℕ) ≤ (i : ℕ) + m := by
            by_contra hbig
            have hi0 : (i : ℕ) = 0 := by have := j.isLt; omega
            have hj_last : (j : ℕ) + 1 = m + 2 := by have := j.isLt; omega
            exact hij' (Fin.ext (by simp [j', hi0, hj_last]))
          have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by
            exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from hlt)
          have hj_le_im' : (j : ℝ) ≤ (i : ℝ) + (m : ℝ) := by exact_mod_cast hj_le_im
          refine le_circleDist2Pi_of_mem_Icc hr0 ⟨?_, ?_⟩ <;> (rw [sectorCenter_def]; nlinarith)
        · exact absurd rfl hij
        · have hji2 : (j : ℕ) + 2 ≤ (i : ℕ) := by
            by_contra hsmall
            have hi_eq : (i : ℕ) = (j : ℕ) + 1 := by have : (j : ℕ) < (i : ℕ) := hgt; omega
            have hlt_m : (j : ℕ) + 1 < m + 2 := by rw [← hi_eq]; exact i.isLt
            exact hij' (Fin.ext (by simp [j', hi_eq, Nat.mod_eq_of_lt hlt_m]))
          have hji2' : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hji2
          have hi_ub : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
          have hj_lb : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
          rw [← circleDist2Pi_periodic (t - sectorCenter m δ i)]
          refine le_circleDist2Pi_of_mem_Icc hr0 ⟨?_, ?_⟩ <;> (rw [sectorCenter_def]; nlinarith)
      rw [ddPeriodicWeight_def]
      have hle0 : ((sectorPitch m + δ) / 2 - circleDist2Pi (t - sectorCenter m δ i)) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      rw [min_eq_right (by linarith), max_eq_left hle0]
    have hsum_pair :
        (∑ i : Fin (m + 2), ddPeriodicWeight m δ i t) =
          ddPeriodicWeight m δ j t + ddPeriodicWeight m δ j' t := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, j'} : Finset (Fin (m + 2))))]
      · exact Finset.sum_pair hjj'
      · intro i _ hi_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
        exact hw_other i hi_not.1 hi_not.2
    rw [hsum_pair, hw_j, hw_j', ← add_div]
    have hnum : (((j : ℝ) + 1) * sectorPitch m - t) +
        (t - (((j : ℝ) + 1) * sectorPitch m - δ)) = δ := by ring
    rw [hnum, div_self hδ_pos.ne']

/-- Quotient lift of `ddPeriodicWeight m δ i` to the additive circle `AddCircle (2 * Real.pi)`. -/
noncomputable def ddPeriodicWeightCircle (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    AddCircle (2 * Real.pi) → ℝ := (ddPeriodicWeight_periodic m δ i).lift
lemma ddPeriodicWeightCircle_def (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    ddPeriodicWeightCircle m δ i = (ddPeriodicWeight_periodic m δ i).lift := by rfl

@[simp, grind =]
lemma ddPeriodicWeightCircle_coe (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) (θ : ℝ) :
    ddPeriodicWeightCircle m δ i (θ : AddCircle (2 * Real.pi)) = ddPeriodicWeight m δ i θ := by rfl

/-- `ddPeriodicWeightCircle m δ i` is continuous on `AddCircle (2 * Real.pi)`. -/
theorem ddPeriodicWeightCircle_continuous (m : ℕ) (δ : ℝ) (i : Fin (m + 2)) :
    Continuous (ddPeriodicWeightCircle m δ i) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (ddPeriodicWeight_continuous m δ i)

/-- Every `ddPeriodicWeightCircle m δ i` value lies in `[0, 1]`. -/
theorem ddPeriodicWeightCircle_mem_Icc (m : ℕ) (δ : ℝ) (i : Fin (m + 2))
    (z : AddCircle (2 * Real.pi)) :
    0 ≤ ddPeriodicWeightCircle m δ i z ∧ ddPeriodicWeightCircle m δ i z ≤ 1 :=
  QuotientAddGroup.induction_on z fun θ ↦ ddPeriodicWeight_mem_Icc m δ i θ

/-- Exact partition of unity on `AddCircle (2 * Real.pi)` for `(m + 2)` overlapping sectors. -/
theorem ddPeriodicWeightCircle_sum_eq_one (m : ℕ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < sectorPitch m) (z : AddCircle (2 * Real.pi)) :
    ∑ i : Fin (m + 2), ddPeriodicWeightCircle m δ i z = 1 :=
  QuotientAddGroup.induction_on z fun θ ↦ ddPeriodicWeight_sum_eq_one m hδ_pos hδ_lt θ

/-- Concrete instantiation for the four-sector (`m = 2`, `k = 4`) annular combustion chamber
decomposition with overlap angle `π / 9` radians (`π / 9 < π / 2 = sectorPitch 2`). -/
theorem rdre4Sector_sum_eq_one (θ : ℝ) :
    ∑ i : Fin 4, ddPeriodicWeight 2 (Real.pi / 9) i θ = 1 := by
  refine ddPeriodicWeight_sum_eq_one 2 (by positivity) ?_ θ
  rw [sectorPitch_def]; linarith [Real.pi_pos]

end Papers.arxiv_2311_00883
