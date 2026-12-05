module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Van Vu, Tomotaka Kuwahara, Keiji Saito,
   "Optimal light cone for macroscopic particle transport in long-range systems: A quantum speed
   limit approach", arXiv:2307.01059 (v1), https://arxiv.org/abs/2307.01059, DOI:
   https://doi.org/10.22331/q-2024-09-25-1483. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bosonic Lattice Fock Sector, Long-Range Bose--Hubbard Hamiltonians, and Lattice Geometry

Foundational definitions and algebraic identities for the $\mathcal{N}$-boson Fock sector on a
finite lattice $\Lambda$, bosonic creation, annihilation, number, and hopping operators, diagonal
interactions, Mott-basis and region-occupation projections, von Neumann quantum evolution, and
Euclidean lattice ball/shell geometry.

## Main declarations

- `FockConfig`: $\mathcal{N}$-boson occupation vectors $\vec{N} : \Lambda \to \mathbb{N}$
  with $\sum_{i \in \Lambda} N_i = \mathcal{N}$, with `Fintype`, `DecidableEq`, and `hopConfig`.
- `bosonAnnihil`, `bosonCreate`, `bosonNumber`, `bosonHop`, `regionNumber`, `concentrationOp`:
  bosonic Fock-sector ladder, number, hopping, and concentration matrices.
- `mottProj`, `regionNumberLeProj`, `regionNumberGeProj`, `IsDiagonalInMottBasis`,
  `quantumExp`: Mott projections, threshold projections, diagonal interaction predicate, and
  quantum expectation $\langle A \rangle_\varrho = \mathrm{Re}\,\mathrm{tr}(A\varrho)$.
- `LongRangeBoseHubbard`, `LongRangeBoseHubbard.hamiltonian`, `IsVonNeumannEvolution`:
  time-dependent long-range Bose--Hubbard Hamiltonian and von Neumann evolution
  $\dot{\varrho}_t = -i[H_t, \varrho_t]$.
- `densityMatrix_bosonHop_cauchySchwarz`, `densityMatrix_offDiag_cauchySchwarz`:
  Cauchy--Schwarz inequalities for hopping expectation values and density-matrix coherences.
- `siteBall`, `siteShell`, `IsUnitSpacedLattice`, `HasShellBound`, `regionDist`:
  Euclidean lattice geometry, ball-shell decompositions, and minimum region distance $d_{XY}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.01059v1`), Section 2
(`Results`) and Appendix A (`Methods`, Eqs. (1)--(4), (18)--(24)).
See `README.md#formalization-notes` for formalization notes (notably Eq. (24) is stated for
$r \ge 0$ in the source, whereas shells for $\ell \ge 1$ are used in the proof).
-/

public section

noncomputable section

open Complex Filter Set
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2307_01059

/-! ### 1. $\mathcal{N}$-Boson Fock Sector Configurations -/

/-- An $\mathcal{N}$-boson Fock configuration (Mott occupation vector) on a finite site type
`Λ`, assigning nonnegative integer occupation numbers summing to `N`. -/
@[ext]
structure FockConfig (Λ : Type*) [Fintype Λ] (N : ℕ) where
  /-- Site occupation number `occ i` at site `i : Λ`. -/
  occ : Λ → ℕ
  /-- Conservation of total particle number `∑ i, occ i = N`. -/
  sum_eq : ∑ i : Λ, occ i = N

namespace FockConfig

section Basic

variable {Λ : Type*} [Fintype Λ] {N : ℕ}

instance instDecidableEq : DecidableEq (FockConfig Λ N) :=
  fun u v ↦ decidable_of_iff (∀ i : Λ, u.occ i = v.occ i)
    (funext_iff.symm.trans FockConfig.ext_iff.symm)

/-- Every site occupation in an `N`-boson configuration is at most `N`. -/
theorem occ_le (v : FockConfig Λ N) (i : Λ) : v.occ i ≤ N := by
  calc
    v.occ i ≤ ∑ j : Λ, v.occ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = N := v.sum_eq

instance instFintype [DecidableEq Λ] : Fintype (FockConfig Λ N) :=
  let e : FockConfig Λ N ≃ {f : Λ → Fin (N + 1) // ∑ i : Λ, (f i : ℕ) = N} :=
    { toFun := fun v ↦ ⟨fun i ↦ ⟨v.occ i, Nat.lt_succ_of_le (v.occ_le i)⟩, v.sum_eq⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.1 i : ℕ), f.2⟩
      left_inv := fun v ↦ by ext i; rfl
      right_inv := fun f ↦ by ext i; rfl }
  Fintype.ofEquiv _ e.symm

/-- Concentrate all `N` bosons on a single lattice site `i₀`. -/
def singleSite [DecidableEq Λ] (i₀ : Λ) (N : ℕ) : FockConfig Λ N where
  occ i := if i = i₀ then N else 0
  sum_eq := by simp

@[simp, grind =]
lemma singleSite_occ [DecidableEq Λ] (i₀ i : Λ) (N : ℕ) :
    (singleSite i₀ N).occ i = if i = i₀ then N else 0 := by
  rfl

instance instNonempty [Nonempty Λ] : Nonempty (FockConfig Λ N) := by
  classical
  exact ⟨singleSite (Classical.arbitrary Λ) N⟩

/-- Remove one boson from site `i` of configuration `v`, given `0 < v.occ i`. -/
def annihilateConfig [DecidableEq Λ] (v : FockConfig Λ N) (i : Λ) (hi : 0 < v.occ i) :
    FockConfig Λ (N - 1) where
  occ k := if k = i then v.occ i - 1 else v.occ k
  sum_eq := by
    have hsplit := Finset.add_sum_erase Finset.univ v.occ (Finset.mem_univ i)
    have hsplit' := Finset.add_sum_erase Finset.univ
      (fun k ↦ if k = i then v.occ i - 1 else v.occ k) (Finset.mem_univ i)
    have hcongr : ∑ x ∈ Finset.univ.erase i, (if x = i then v.occ i - 1 else v.occ x) =
        ∑ x ∈ Finset.univ.erase i, v.occ x :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
    simp only [↓reduceIte] at hsplit'
    rw [← hsplit', hcongr]
    have hle : 1 ≤ v.occ i := hi
    have hvsum := v.sum_eq
    omega

@[simp, grind =]
lemma annihilateConfig_occ [DecidableEq Λ] (v : FockConfig Λ N) (i k : Λ) (hi : 0 < v.occ i) :
    (annihilateConfig v i hi).occ k = if k = i then v.occ i - 1 else v.occ k := by
  rfl

/-- Transfer one boson from site `j` to site `i` in `v`, given `i ≠ j` and `0 < v.occ j`. -/
def hopConfig [DecidableEq Λ] (v : FockConfig Λ N) (i j : Λ) (hij : i ≠ j) (hj : 0 < v.occ j) :
    FockConfig Λ N where
  occ k := if k = i then v.occ i + 1 else if k = j then v.occ j - 1 else v.occ k
  sum_eq := by
    let f : Λ → ℕ := fun k ↦
      if k = i then v.occ i + 1 else if k = j then v.occ j - 1 else v.occ k
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
    have hj_step := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
    have hi_step := Finset.add_sum_erase (Finset.univ.erase j) f hi_mem
    have hfi : f i = v.occ i + 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hfj : f j = v.occ j - 1 := by simp [f, hij.symm]
    have hcongr : ∑ x ∈ (Finset.univ.erase j).erase i, f x =
        ∑ x ∈ (Finset.univ.erase j).erase i, v.occ x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxi : x ≠ i := Finset.ne_of_mem_erase hx
        have hxj : x ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [f, hxi, hxj]
    have hv1 := Finset.add_sum_erase Finset.univ v.occ (Finset.mem_univ j)
    have hv2 := Finset.add_sum_erase (Finset.univ.erase j) v.occ hi_mem
    have hvsum := v.sum_eq
    change ∑ k : Λ, f k = N
    rw [← hj_step, ← hi_step, hfj, hfi, hcongr]
    omega

@[simp, grind =]
lemma hopConfig_occ [DecidableEq Λ] (v : FockConfig Λ N) (i j k : Λ) (hij : i ≠ j)
    (hj : 0 < v.occ j) :
    (hopConfig v i j hij hj).occ k =
      if k = i then v.occ i + 1 else if k = j then v.occ j - 1 else v.occ k := by
  rfl

lemma hopConfig_hopConfig [DecidableEq Λ] (v : FockConfig Λ N) (i j : Λ) (hij : i ≠ j)
    (hj : 0 < v.occ j) :
    hopConfig (hopConfig v i j hij hj) j i hij.symm (by simp) = v := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]; omega
    · simp [hki, hkj]

/-- Total occupation number inside region `X ⊆ Λ`. -/
def regionOcc (v : FockConfig Λ N) (X : Finset Λ) : ℕ :=
  ∑ i ∈ X, v.occ i

lemma regionOcc_def (v : FockConfig Λ N) (X : Finset Λ) :
    v.regionOcc X = ∑ i ∈ X, v.occ i := by
  rfl

lemma regionOcc_add_compl [DecidableEq Λ] (v : FockConfig Λ N) (X : Finset Λ) :
    v.regionOcc X + v.regionOcc (Finset.univ \ X) = N := by
  rw [regionOcc_def, regionOcc_def, add_comm, Finset.sum_sdiff (Finset.subset_univ X), v.sum_eq]

lemma regionOcc_le (v : FockConfig Λ N) (X : Finset Λ) : v.regionOcc X ≤ N := by
  calc
    v.regionOcc X ≤ ∑ i : Λ, v.occ i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = N := v.sum_eq

lemma regionOcc_mono {X Y : Finset Λ} (hXY : X ⊆ Y) (v : FockConfig Λ N) :
    v.regionOcc X ≤ v.regionOcc Y :=
  Finset.sum_le_sum_of_subset hXY

end Basic

end FockConfig

/-! ### 2. Bosonic Ladder, Number, Hopping, and Projection Operators -/

section BosonicOperators

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}

/-- Bosonic annihilation matrix `b_i : H_{Λ, N} → H_{Λ, N - 1}` mapping `|v⟩` to
`√(v_i) |v - e_i⟩` when `v_i ≥ 1` and `0` otherwise. -/
def bosonAnnihil (i : Λ) : Matrix (FockConfig Λ (N - 1)) (FockConfig Λ N) ℂ :=
  Matrix.of fun u v ↦
    if h : 0 < v.occ i then
      if u = FockConfig.annihilateConfig v i h then (Real.sqrt (v.occ i : ℝ) : ℂ) else 0
    else 0

lemma bosonAnnihil_def (i : Λ) :
    bosonAnnihil (Λ := Λ) (N := N) i =
      Matrix.of fun u v ↦
        if h : 0 < v.occ i then
          if u = FockConfig.annihilateConfig v i h then (Real.sqrt (v.occ i : ℝ) : ℂ) else 0
        else 0 := by
  rfl

@[simp, grind =]
lemma bosonAnnihil_apply (i : Λ) (u : FockConfig Λ (N - 1)) (v : FockConfig Λ N) :
    bosonAnnihil i u v =
      if h : 0 < v.occ i then
        if u = FockConfig.annihilateConfig v i h then (Real.sqrt (v.occ i : ℝ) : ℂ) else 0
      else 0 := by
  rfl

/-- Bosonic creation matrix `b_i† : H_{Λ, N - 1} → H_{Λ, N}`, conjugate transpose of
`bosonAnnihil i`. -/
def bosonCreate (i : Λ) : Matrix (FockConfig Λ N) (FockConfig Λ (N - 1)) ℂ :=
  (bosonAnnihil i)ᴴ

lemma bosonCreate_def (i : Λ) :
    bosonCreate (Λ := Λ) (N := N) i = (bosonAnnihil i)ᴴ := by
  rfl

@[simp, grind =]
lemma conjTranspose_bosonAnnihil (i : Λ) :
    (bosonAnnihil (Λ := Λ) (N := N) i)ᴴ = bosonCreate i := by
  rfl

@[simp, grind =]
lemma conjTranspose_bosonCreate (i : Λ) :
    (bosonCreate (Λ := Λ) (N := N) i)ᴴ = bosonAnnihil i := by
  rw [bosonCreate_def, Matrix.conjTranspose_conjTranspose]

lemma bosonCreate_apply (i : Λ) (v : FockConfig Λ N) (u : FockConfig Λ (N - 1)) :
    bosonCreate i v u =
      if h : 0 < v.occ i then
        if u = FockConfig.annihilateConfig v i h then (Real.sqrt (v.occ i : ℝ) : ℂ) else 0
      else 0 := by
  rw [bosonCreate_def, Matrix.conjTranspose_apply, bosonAnnihil_apply]
  split_ifs <;> simp

/-- Site number operator `n_i = b_i† b_i` on the `N`-boson Fock sector. -/
def bosonNumber (i : Λ) : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  bosonCreate i * bosonAnnihil i

lemma bosonNumber_def (i : Λ) :
    bosonNumber (Λ := Λ) (N := N) i = bosonCreate i * bosonAnnihil i := by
  rfl

private lemma annihilateConfig_inj {u v : FockConfig Λ N} {i : Λ}
    (hu : 0 < u.occ i) (hv : 0 < v.occ i)
    (heq : FockConfig.annihilateConfig u i hu = FockConfig.annihilateConfig v i hv) : u = v := by
  ext k
  have hk := congrArg (fun w : FockConfig Λ (N - 1) ↦ w.occ k) heq
  by_cases hki : k = i
  · subst hki; simp at hk; omega
  · simpa [hki] using hk

/-- In the Mott basis `|v⟩`, `n_i` is diagonal with eigenvalue `v.occ i`. -/
theorem bosonNumber_eq_diagonal (i : Λ) :
    bosonNumber (Λ := Λ) (N := N) i = Matrix.diagonal fun v ↦ (v.occ i : ℂ) := by
  ext u v
  rw [bosonNumber_def, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hv : 0 < u.occ i
    · have huniq : ∀ w : FockConfig Λ (N - 1),
          bosonCreate i u w * bosonAnnihil i w u =
            if w = FockConfig.annihilateConfig u i hv then (u.occ i : ℂ) else 0 := fun w ↦ by
        rw [bosonCreate_apply, bosonAnnihil_apply]
        simp only [hv, ↓reduceDIte]
        by_cases hw : w = FockConfig.annihilateConfig u i hv
        · subst hw
          simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_natCast]
        · simp [hw]
      simp_rw [huniq]
      simp
    · have h0 : u.occ i = 0 := Nat.eq_zero_of_not_pos hv
      simp only [h0, Nat.cast_zero]
      exact Finset.sum_eq_zero fun w _ ↦ by simp [bosonCreate_apply, bosonAnnihil_apply, hv]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [bosonCreate_apply, bosonAnnihil_apply]
    by_cases hu : 0 < u.occ i <;> by_cases hv : 0 < v.occ i
    · simp only [hu, hv, ↓reduceDIte]
      split_ifs with hw1 hw2
      · exact absurd (annihilateConfig_inj hu hv (hw1.symm.trans hw2)) huv
      · simp
      · simp
      · simp
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]

@[simp, grind =]
lemma bosonNumber_apply (i : Λ) (u v : FockConfig Λ N) :
    bosonNumber i u v = if u = v then (v.occ i : ℂ) else 0 := by
  rw [bosonNumber_eq_diagonal, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

theorem bosonNumber_isHermitian (i : Λ) : (bosonNumber (Λ := Λ) (N := N) i).IsHermitian := by
  rw [bosonNumber_def, ← conjTranspose_bosonAnnihil]
  exact Matrix.isHermitian_conjTranspose_mul_self (bosonAnnihil i)

/-- Bosonic hopping operator `b_i† b_j` on the `N`-boson Fock sector. -/
def bosonHop (i j : Λ) : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  bosonCreate i * bosonAnnihil j

lemma bosonHop_def (i j : Λ) :
    bosonHop (Λ := Λ) (N := N) i j = bosonCreate i * bosonAnnihil j := by
  rfl

@[simp, grind =]
lemma bosonHop_self (i : Λ) : bosonHop (Λ := Λ) (N := N) i i = bosonNumber i := by
  rfl

@[simp, grind =]
lemma conjTranspose_bosonHop (i j : Λ) :
    (bosonHop (Λ := Λ) (N := N) i j)ᴴ = bosonHop j i := by
  rw [bosonHop_def, Matrix.conjTranspose_mul, conjTranspose_bosonAnnihil,
    conjTranspose_bosonCreate, bosonHop_def]

lemma bosonHop_apply_ne {i j : Λ} (hij : i ≠ j) (u v : FockConfig Λ N) :
    bosonHop i j u v =
      if hv : 0 < v.occ j then
        if u = FockConfig.hopConfig v i j hij hv then
          (Real.sqrt ((v.occ i + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (v.occ j : ℝ) : ℂ)
        else 0
      else 0 := by
  rw [bosonHop_def, Matrix.mul_apply]
  by_cases hv : 0 < v.occ j
  · simp only [hv, ↓reduceDIte]
    let w₀ := FockConfig.annihilateConfig v j hv
    have huniq : ∀ w : FockConfig Λ (N - 1),
        bosonCreate i u w * bosonAnnihil j w v =
          if w = w₀ then bosonCreate i u w₀ * (Real.sqrt (v.occ j : ℝ) : ℂ) else 0 := fun w ↦ by
      rw [bosonAnnihil_apply]
      simp only [hv, ↓reduceDIte]
      by_cases hw : w = w₀
      · subst hw; simp [w₀]
      · simp [w₀, hw]
    simp_rw [huniq]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ w₀) h),
      bosonCreate_apply]
    by_cases hu : 0 < u.occ i
    · simp only [hu, ↓reduceDIte]
      have heq_iff : w₀ = FockConfig.annihilateConfig u i hu ↔
          u = FockConfig.hopConfig v i j hij hv := by
        constructor
        · intro h
          ext k
          have hk := congrArg (fun z : FockConfig Λ (N - 1) ↦ z.occ k) h
          by_cases hki : k = i
          · subst hki; simp [w₀, hij] at hk; simp; omega
          · by_cases hkj : k = j
            · subst hkj; simp [w₀, hij.symm] at hk; simp [hij.symm]; omega
            · simpa [w₀, hki, hkj] using hk.symm
        · intro h
          subst h
          ext k
          by_cases hki : k = i
          · subst hki; simp [w₀, hij]
          · by_cases hkj : k = j
            · subst hkj; simp [w₀, hij.symm]
            · simp [w₀, hki, hkj]
      split_ifs with h1 h2 h2
      · have hocc : u.occ i = v.occ i + 1 := by rw [h2]; simp
        rw [hocc]
      · exact absurd (heq_iff.1 h1) h2
      · exact absurd (heq_iff.2 h2) h1
      · simp
    · have hne : u ≠ FockConfig.hopConfig v i j hij hv := by
        intro h
        have hpos : 0 < u.occ i := by rw [h]; simp
        exact hu hpos
      simp [hu, hne]
  · simp only [hv, ↓reduceDIte]
    exact Finset.sum_eq_zero fun w _ ↦ by simp [bosonAnnihil_apply, hv]

lemma bosonHop_apply_hopConfig {i j : Λ} (hij : i ≠ j) (v : FockConfig Λ N) (hv : 0 < v.occ j) :
    bosonHop i j (FockConfig.hopConfig v i j hij hv) v =
      (Real.sqrt ((v.occ i + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (v.occ j : ℝ) : ℂ) := by
  rw [bosonHop_apply_ne hij]
  simp [hv]

/-- Commutation relation `[n_k, b_i† b_j] = (δ_{ki} - δ_{kj}) b_i† b_j` for `i ≠ j`. -/
theorem commutator_bosonNumber_bosonHop (k : Λ) {i j : Λ} (hij : i ≠ j) :
    bosonNumber (Λ := Λ) (N := N) k * bosonHop i j - bosonHop i j * bosonNumber k =
      (if k = i then bosonHop i j else 0) - (if k = j then bosonHop i j else 0) := by
  ext u v
  rw [Matrix.sub_apply, Matrix.sub_apply, bosonNumber_eq_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  have hrhs_i : (if k = i then bosonHop (Λ := Λ) (N := N) i j else 0) u v =
      if k = i then bosonHop i j u v else 0 := by
    by_cases h : k = i <;> simp [h]
  have hrhs_j : (if k = j then bosonHop (Λ := Λ) (N := N) i j else 0) u v =
      if k = j then bosonHop i j u v else 0 := by
    by_cases h : k = j <;> simp [h]
  rw [hrhs_i, hrhs_j, bosonHop_apply_ne hij]
  by_cases hv : 0 < v.occ j
  · by_cases huv : u = FockConfig.hopConfig v i j hij hv
    · subst huv
      by_cases hki : k = i
      · subst hki
        have hkj : k ≠ j := hij
        simp only [hv, ↓reduceDIte, ↓reduceIte, hkj, FockConfig.hopConfig_occ]
        push_cast; ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [hv, ↓reduceDIte, hki, ↓reduceIte, FockConfig.hopConfig_occ]
          have hle : 1 ≤ v.occ k := hv
          rw [Nat.cast_sub hle, Nat.cast_one]
          push_cast; ring
        · simp [hv, hki, hkj]; ring
    · simp [hv, huv]
  · simp [hv]

/-- Local boson number operator `n_X = ∑ i ∈ X, n_i` on region `X`. -/
def regionNumber (X : Finset Λ) : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  ∑ i ∈ X, bosonNumber i

lemma regionNumber_def (X : Finset Λ) :
    regionNumber (Λ := Λ) (N := N) X = ∑ i ∈ X, bosonNumber i := by
  rfl

theorem regionNumber_eq_diagonal (X : Finset Λ) :
    regionNumber (Λ := Λ) (N := N) X = Matrix.diagonal fun v ↦ (v.regionOcc X : ℂ) := by
  rw [regionNumber_def]
  ext u v
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp_rw [bosonNumber_apply]
  by_cases huv : u = v
  · subst huv; simp [FockConfig.regionOcc_def]
  · simp [huv]

theorem regionNumber_isHermitian (X : Finset Λ) :
    (regionNumber (Λ := Λ) (N := N) X).IsHermitian := by
  rw [regionNumber_eq_diagonal]
  exact Matrix.isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_natCast _

/-- Total particle number operator acts as scalar `N • 1` on the `N`-boson sector. -/
theorem regionNumber_univ :
    regionNumber (Λ := Λ) (N := N) Finset.univ = (N : ℂ) • (1 : Matrix _ _ ℂ) := by
  rw [regionNumber_eq_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    have hocc : u.regionOcc Finset.univ = N := by
      rw [FockConfig.regionOcc_def]; exact u.sum_eq
    simp [hocc]
  · simp [huv]

/-- Concentration operator `n̄_X = n_X / N` on region `X` (for `N > 0`). -/
def concentrationOp (X : Finset Λ) : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  ((N : ℂ)⁻¹) • regionNumber X

lemma concentrationOp_def (X : Finset Λ) :
    concentrationOp (Λ := Λ) (N := N) X = ((N : ℂ)⁻¹) • regionNumber X := by
  rfl

end BosonicOperators

section ProjectionsAndExp

variable {Λ : Type*} [Fintype Λ] {N : ℕ}

/-- Mott projection `Π_v = |v⟩⟨v|` onto configuration `v`. -/
def mottProj (v : FockConfig Λ N) : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  Matrix.diagonal fun u ↦ if u = v then 1 else 0

lemma mottProj_def (v : FockConfig Λ N) :
    mottProj v = Matrix.diagonal fun u ↦ if u = v then 1 else 0 := by
  rfl

@[simp, grind =]
lemma mottProj_apply (v u w : FockConfig Λ N) :
    mottProj v u w = if u = w then (if u = v then 1 else 0) else 0 := by
  rw [mottProj_def, Matrix.diagonal_apply]

/-- Projection `P_{n_X ≤ N₀}` onto Mott states with at most `N₀` bosons in `X`. -/
def regionNumberLeProj (X : Finset Λ) (N₀ : ℕ) :
    Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  Matrix.diagonal fun v ↦ if v.regionOcc X ≤ N₀ then 1 else 0

lemma regionNumberLeProj_def (X : Finset Λ) (N₀ : ℕ) :
    regionNumberLeProj (Λ := Λ) (N := N) X N₀ =
      Matrix.diagonal fun v ↦ if v.regionOcc X ≤ N₀ then 1 else 0 := by
  rfl

/-- Projection `P_{n_X ≥ K}` onto Mott states with at least `K` bosons in `X`. -/
def regionNumberGeProj (X : Finset Λ) (K : ℕ) :
    Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  Matrix.diagonal fun v ↦ if K ≤ v.regionOcc X then 1 else 0

lemma regionNumberGeProj_def (X : Finset Λ) (K : ℕ) :
    regionNumberGeProj (Λ := Λ) (N := N) X K =
      Matrix.diagonal fun v ↦ if K ≤ v.regionOcc X then 1 else 0 := by
  rfl

/-- An operator is a function of `{n_i}_{i ∈ Λ}` (diagonal in the Mott basis `|v⟩`). -/
def IsDiagonalInMottBasis (V : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) : Prop :=
  ∃ f : FockConfig Λ N → ℝ, V = Matrix.diagonal fun v ↦ (f v : ℂ)

lemma isDiagonalInMottBasis_iff (V : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) :
    IsDiagonalInMottBasis V ↔ ∃ f : FockConfig Λ N → ℝ, V = Matrix.diagonal fun v ↦ (f v : ℂ) := by
  rfl

lemma IsDiagonalInMottBasis.isHermitian {V : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (hV : IsDiagonalInMottBasis V) : V.IsHermitian := by
  rcases hV with ⟨f, rfl⟩
  exact Matrix.isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _

end ProjectionsAndExp

section TraceAndExp

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}

lemma IsDiagonalInMottBasis.commute_diagonal {V : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (hV : IsDiagonalInMottBasis V) (g : FockConfig Λ N → ℂ) :
    Commute V (Matrix.diagonal g) := by
  rcases hV with ⟨f, rfl⟩
  ext u v
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; simp [mul_comm]
  · simp [huv]

/-- Real quantum expectation value `⟨A⟩_ρ = Re tr(A ρ)`. -/
def quantumExp (ρ A : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) : ℝ :=
  (Matrix.trace (A * ρ)).re

lemma quantumExp_def (ρ A : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) :
    quantumExp ρ A = (Matrix.trace (A * ρ)).re := by
  rfl

private lemma trace_diagonal_mul_eq {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (ρ : Matrix α α ℂ) :
    (Matrix.diagonal d * ρ).trace = ∑ v : α, d v * ρ v v := by
  rw [Matrix.trace]
  simp [Matrix.diag_apply, Matrix.diagonal_mul]

lemma quantumExp_mottProj {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (v : FockConfig Λ N) :
    quantumExp ρ (mottProj v) = (ρ v v).re := by
  rw [quantumExp_def, mottProj_def, trace_diagonal_mul_eq]
  simp

lemma quantumExp_regionNumberLeProj {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (X : Finset Λ) (N₀ : ℕ) :
    quantumExp ρ (regionNumberLeProj X N₀) =
      ∑ v : FockConfig Λ N with v.regionOcc X ≤ N₀, (ρ v v).re := by
  rw [quantumExp_def, regionNumberLeProj_def, trace_diagonal_mul_eq]
  simp only [Complex.re_sum, apply_ite, ite_mul, one_mul, zero_mul, Complex.zero_re]
  rw [Finset.sum_filter]

lemma quantumExp_regionNumberGeProj {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (X : Finset Λ) (K : ℕ) :
    quantumExp ρ (regionNumberGeProj X K) =
      ∑ v : FockConfig Λ N with K ≤ v.regionOcc X, (ρ v v).re := by
  rw [quantumExp_def, regionNumberGeProj_def, trace_diagonal_mul_eq]
  simp only [Complex.re_sum, apply_ite, ite_mul, one_mul, zero_mul, Complex.zero_re]
  rw [Finset.sum_filter]

end TraceAndExp

/-! ### 3. Density-Matrix Cauchy--Schwarz Inequalities -/

section CauchySchwarz

private lemma complex_abs_sesquilinear_posSemidef {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (x y : α → ℂ) :
    ‖star x ⬝ᵥ ρ *ᵥ y‖ ^ 2 ≤
      (star x ⬝ᵥ ρ *ᵥ x).re * (star y ⬝ᵥ ρ *ᵥ y).re := by
  have hre_nonneg : ∀ w : α → ℂ, 0 ≤ (star w ⬝ᵥ ρ *ᵥ w).re := fun w ↦
    (Complex.le_def.1 (hρ.dotProduct_mulVec_nonneg w)).1
  have hx0 : 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re := hre_nonneg x
  have hy0 : 0 ≤ (star y ⬝ᵥ ρ *ᵥ y).re := hre_nonneg y
  let z : ℂ := star x ⬝ᵥ ρ *ᵥ y
  by_cases hz : z = 0
  · simp [z, hz, mul_nonneg hx0 hy0]
  · let u : ℂ := z / (‖z‖ : ℂ)
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hzpos.ne'
    have hu_sq : star u * u = 1 := by
      calc
        star u * u = (star z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) := by
            simp [u, Complex.conj_ofReal]
        _ = (star z * z) / ((‖z‖ : ℂ) ^ 2) := by ring
        _ = ((‖z‖ : ℂ) ^ 2) / ((‖z‖ : ℂ) ^ 2) := by
            rw [Complex.star_def, Complex.conj_mul']
        _ = 1 := div_self (pow_ne_zero 2 hnorm_ne)
    have hzu : star u * z = (‖z‖ : ℂ) := by
      calc
        star u * z = (star z / (‖z‖ : ℂ)) * z := by
            simp [u, Complex.conj_ofReal]
        _ = (star z * z) / (‖z‖ : ℂ) := by ring
        _ = ((‖z‖ : ℂ) ^ 2) / (‖z‖ : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']
        _ = (‖z‖ : ℂ) := by field_simp [hnorm_ne]
    have huz : star z * u = (‖z‖ : ℂ) := by
      calc
        star z * u = star (star u * z) := by simp [mul_comm]
        _ = (‖z‖ : ℂ) := by rw [hzu, Complex.star_def, Complex.conj_ofReal]
    have hherm : star y ⬝ᵥ ρ *ᵥ x = star z := by
      have h1 : ∀ a b : α → ℂ, star b ⬝ᵥ ρ *ᵥ a = star (star a ⬝ᵥ ρ *ᵥ b) := fun a b ↦ by
        have hL : star b ⬝ᵥ ρ *ᵥ a = ∑ i, ∑ j, star (b i) * (ρ i j * a j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        have hR : star (star a ⬝ᵥ ρ *ᵥ b) =
            ∑ j, ∑ i, a j * (star (ρ j i) * star (b i)) := by
          dsimp only [dotProduct, Matrix.mulVec]
          rw [star_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul, Pi.star_apply, star_star, star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul]; ring
        rw [hL, hR, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij := hρ.isHermitian.apply j i
        change star (ρ i j) = ρ j i at hij
        rw [hij]; ring
      exact h1 x y
    have hquad : ∀ t : ℝ,
        0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re - 2 * t * ‖z‖ + t ^ 2 * (star y ⬝ᵥ ρ *ᵥ y).re := fun t ↦ by
      let w : α → ℂ := x - ((t : ℂ) * star u) • y
      have hw : 0 ≤ (star w ⬝ᵥ ρ *ᵥ w).re := hre_nonneg w
      have hstarw : star w = star x - ((t : ℂ) * u) • star y := by
        ext a; simp [w, mul_comm]
      have hexp : star w ⬝ᵥ ρ *ᵥ w =
          (star x ⬝ᵥ ρ *ᵥ x) - (2 * t : ℂ) * (‖z‖ : ℂ) +
            ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ ρ *ᵥ y) := by
        rw [hstarw]
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hzx : star x ⬝ᵥ ρ *ᵥ y = z := rfl
        rw [hzx, hherm]
        calc
          _ = (star x ⬝ᵥ ρ *ᵥ x) - (t : ℂ) * (star z * u + star u * z) +
              ((t : ℂ) ^ 2) * (star u * u) * (star y ⬝ᵥ ρ *ᵥ y) := by ring
          _ = (star x ⬝ᵥ ρ *ᵥ x) - (2 * t : ℂ) * (‖z‖ : ℂ) +
                ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ ρ *ᵥ y) := by
              rw [hzu, huz, hu_sq]; push_cast; ring
      have hre : (star w ⬝ᵥ ρ *ᵥ w).re =
          (star x ⬝ᵥ ρ *ᵥ x).re - 2 * t * ‖z‖ + t ^ 2 * (star y ⬝ᵥ ρ *ᵥ y).re := by
        rw [hexp]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat]
        ring
      linarith
    by_cases hyz : (star y ⬝ᵥ ρ *ᵥ y).re = 0
    · by_contra hlt
      push Not at hlt
      rw [hyz, mul_zero] at hlt
      have hbad := hquad (((star x ⬝ᵥ ρ *ᵥ x).re + 1) / (2 * ‖z‖))
      rw [hyz, mul_zero, add_zero] at hbad
      have hcancel : 2 * (((star x ⬝ᵥ ρ *ᵥ x).re + 1) / (2 * ‖z‖)) * ‖z‖ =
          (star x ⬝ᵥ ρ *ᵥ x).re + 1 := by field_simp [hzpos.ne']
      linarith
    · have hypos : 0 < (star y ⬝ᵥ ρ *ᵥ y).re := lt_of_le_of_ne hy0 (Ne.symm hyz)
      have hbad := hquad (‖z‖ / (star y ⬝ᵥ ρ *ᵥ y).re)
      have hsimp : (star x ⬝ᵥ ρ *ᵥ x).re - 2 * (‖z‖ / (star y ⬝ᵥ ρ *ᵥ y).re) * ‖z‖ +
          (‖z‖ / (star y ⬝ᵥ ρ *ᵥ y).re) ^ 2 * (star y ⬝ᵥ ρ *ᵥ y).re =
          (star x ⬝ᵥ ρ *ᵥ x).re - ‖z‖ ^ 2 / (star y ⬝ᵥ ρ *ᵥ y).re := by
        field_simp [hypos.ne']; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hypos] at hbad
      exact hbad

/-- Off-diagonal coherence bound for density matrices:
`‖ρ u v‖ ^ 2 ≤ (ρ u u).re * (ρ v v).re`. -/
theorem densityMatrix_offDiag_cauchySchwarz {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) (u v : α) :
    ‖ρ u v‖ ^ 2 ≤ (ρ u u).re * (ρ v v).re := by
  classical
  have hcs := complex_abs_sesquilinear_posSemidef hρ.posSemidef (Pi.single u 1) (Pi.single v 1)
  have h1 : star (Pi.single u (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single v (1 : ℂ) = ρ u v := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h2 : star (Pi.single u (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single u (1 : ℂ) = ρ u u := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h3 : star (Pi.single v (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single v (1 : ℂ) = ρ v v := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa [h1, h2, h3] using hcs

/-- Cauchy--Schwarz inequality for bosonic hopping expectations in any density matrix:
`|(tr (b_i† b_j ρ)).im| ≤ √(⟨n_i⟩_ρ * ⟨n_j⟩_ρ)`. -/
theorem densityMatrix_bosonHop_cauchySchwarz {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
    {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} (hρ : ρ.IsDensityMatrix) (i j : Λ) :
    |(Matrix.trace (bosonHop i j * ρ)).im| ≤
      Real.sqrt (quantumExp ρ (bosonNumber i) * quantumExp ρ (bosonNumber j)) := by
  have him_le : |(Matrix.trace (bosonHop i j * ρ)).im| ≤ ‖Matrix.trace (bosonHop i j * ρ)‖ :=
    Complex.abs_im_le_norm _
  refine him_le.trans ?_
  have htrace' : ∀ A B : Matrix (FockConfig Λ (N - 1)) (FockConfig Λ N) ℂ,
      Matrix.trace (Aᴴ * B * ρ) =
        ∑ w : FockConfig Λ (N - 1),
          star (fun v ↦ star (B w v)) ⬝ᵥ ρ *ᵥ (fun v ↦ star (A w v)) := by
    intro A B
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ (B * ρ), Matrix.trace]
    dsimp only [Matrix.diag_apply, dotProduct, Matrix.mulVec]
    simp only [Matrix.mul_apply, Pi.star_apply, star_star, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hnum_nonneg : ∀ A : Matrix (FockConfig Λ (N - 1)) (FockConfig Λ N) ℂ,
      ∀ w, 0 ≤ (star (fun v ↦ star (A w v)) ⬝ᵥ ρ *ᵥ (fun v ↦ star (A w v))).re :=
    fun A w ↦ (Complex.le_def.1 (hρ.posSemidef.dotProduct_mulVec_nonneg _)).1
  have hnorm_trace :
      ‖Matrix.trace (bosonHop i j * ρ)‖ ≤
        ∑ w : FockConfig Λ (N - 1),
          Real.sqrt (star (fun v ↦ star (bosonAnnihil j w v)) ⬝ᵥ ρ *ᵥ
              (fun v ↦ star (bosonAnnihil j w v))).re *
            Real.sqrt (star (fun v ↦ star (bosonAnnihil i w v)) ⬝ᵥ ρ *ᵥ
              (fun v ↦ star (bosonAnnihil i w v))).re := by
    rw [bosonHop_def, bosonCreate_def, htrace' (bosonAnnihil i) (bosonAnnihil j)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    have hcs := complex_abs_sesquilinear_posSemidef hρ.posSemidef
      (fun v ↦ star (bosonAnnihil j w v)) (fun v ↦ star (bosonAnnihil i w v))
    rw [← Real.sqrt_mul (hnum_nonneg (bosonAnnihil j) w)]
    exact Real.le_sqrt_of_sq_le hcs
  have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w : FockConfig Λ (N - 1) ↦
      Real.sqrt (star (fun v ↦ star (bosonAnnihil j w v)) ⬝ᵥ ρ *ᵥ
        (fun v ↦ star (bosonAnnihil j w v))).re)
    (fun w : FockConfig Λ (N - 1) ↦
      Real.sqrt (star (fun v ↦ star (bosonAnnihil i w v)) ⬝ᵥ ρ *ᵥ
        (fun v ↦ star (bosonAnnihil i w v))).re)
  have hsq_id : ∀ (k : Λ),
      ∑ w : FockConfig Λ (N - 1),
        (Real.sqrt (star (fun v ↦ star (bosonAnnihil k w v)) ⬝ᵥ ρ *ᵥ
          (fun v ↦ star (bosonAnnihil k w v))).re) ^ 2 =
        quantumExp ρ (bosonNumber k) := fun k ↦ by
    have hcongr : ∑ w : FockConfig Λ (N - 1),
        (Real.sqrt (star (fun v ↦ star (bosonAnnihil k w v)) ⬝ᵥ ρ *ᵥ
          (fun v ↦ star (bosonAnnihil k w v))).re) ^ 2 =
        ∑ w : FockConfig Λ (N - 1),
          (star (fun v ↦ star (bosonAnnihil k w v)) ⬝ᵥ ρ *ᵥ
            (fun v ↦ star (bosonAnnihil k w v))).re :=
      Finset.sum_congr rfl fun w _ ↦ Real.sq_sqrt (hnum_nonneg (bosonAnnihil k) w)
    rw [hcongr, ← Complex.re_sum, ← htrace' (bosonAnnihil k) (bosonAnnihil k),
      ← bosonCreate_def, ← bosonNumber_def, quantumExp_def]
  rw [hsq_id j, hsq_id i, mul_comm (quantumExp ρ (bosonNumber j))] at hcs_fin
  exact hnorm_trace.trans (Real.le_sqrt_of_sq_le hcs_fin)

end CauchySchwarz

/-! ### 4. Time-Dependent Long-Range Bose--Hubbard Hamiltonian & Von Neumann Dynamics -/

section Dynamics

/-- A time-dependent long-range Bose--Hubbard Hamiltonian
`H_t = ∑_{i ≠ j} J_{ij}(t) b_i† b_j + V_t`, with real symmetric hopping `J_{ij}(t) = J_{ji}(t)`
and Mott-diagonal interaction `V_t`. -/
structure LongRangeBoseHubbard (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (N : ℕ) where
  /-- Time-dependent hopping amplitudes `J_{ij}(t)`. -/
  hopping : ℝ → Λ → Λ → ℝ
  /-- Hopping amplitudes are symmetric: `J_{ij}(t) = J_{ji}(t)`. -/
  hopping_symm : ∀ t i j, hopping t i j = hopping t j i
  /-- Time-dependent interaction term `V_t = ∑_{Z ⊆ Λ} h_Z(t)`. -/
  interaction : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ
  /-- `V_t` is an arbitrary real function of `{n_i}_{i ∈ Λ}` (Mott-diagonal). -/
  interaction_diag : ∀ t, IsDiagonalInMottBasis (interaction t)

namespace LongRangeBoseHubbard

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}

/-- Matrix Hamiltonian `H_t` on the `N`-boson Fock sector. -/
def hamiltonian (model : LongRangeBoseHubbard Λ N) (t : ℝ) :
    Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ :=
  (∑ i : Λ, ∑ j : Λ with i ≠ j, (model.hopping t i j : ℂ) • bosonHop i j) +
    model.interaction t

lemma hamiltonian_def (model : LongRangeBoseHubbard Λ N) (t : ℝ) :
    model.hamiltonian t =
      (∑ i : Λ, ∑ j : Λ with i ≠ j, (model.hopping t i j : ℂ) • bosonHop i j) +
        model.interaction t := by
  rfl

/-- `model.hamiltonian t` is Hermitian for every `t`. -/
theorem hamiltonian_isHermitian (model : LongRangeBoseHubbard Λ N) (t : ℝ) :
    (model.hamiltonian t).IsHermitian := by
  rw [hamiltonian_def]
  refine Matrix.IsHermitian.add ?_ (model.interaction_diag t).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_bosonHop]
  calc
    ∑ i : Λ, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
        (model.hopping t i j : ℂ) • bosonHop j i
        = ∑ i : Λ, ∑ j : Λ,
            if i ≠ j then (model.hopping t i j : ℂ) • bosonHop j i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ j : Λ, ∑ i : Λ,
            if i ≠ j then (model.hopping t i j : ℂ) • bosonHop j i else 0 := Finset.sum_comm
    _ = ∑ j : Λ, ∑ i ∈ Finset.univ.filter (fun i ↦ j ≠ i),
            (model.hopping t j i : ℂ) • bosonHop j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, Ne.symm hij, model.hopping_symm t i j]

/-- Power-law hopping bound `|J_{ij}(t)| ≤ J / ‖i - j‖^α` for distinct lattice sites. -/
def HasPowerLawHopping {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} {N : ℕ}
    (model : LongRangeBoseHubbard Λ N) (J α : ℝ) : Prop :=
  ∀ t (i j : Λ), i ≠ j → |model.hopping t i j| ≤ J / dist i.1 j.1 ^ α

lemma hasPowerLawHopping_iff {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} {N : ℕ}
    (model : LongRangeBoseHubbard Λ N) (J α : ℝ) :
    model.HasPowerLawHopping J α ↔
      ∀ t (i j : Λ), i ≠ j → |model.hopping t i j| ≤ J / dist i.1 j.1 ^ α := by
  rfl

end LongRangeBoseHubbard

/-- Density matrix trajectory `ρ_t` satisfying the von Neumann equation
`dρ_t / dt = -i [H_t, ρ_t]` on `[0, τ]`, with continuous hopping amplitudes. -/
structure IsVonNeumannEvolution {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
    (model : LongRangeBoseHubbard Λ N) (ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ)
    (τ : ℝ) : Prop where
  /-- At every time `t ∈ [0, τ]`, `ρ t` is a density matrix. -/
  density : ∀ t ∈ Set.Icc 0 τ, (ρ t).IsDensityMatrix
  /-- Von Neumann ODE `dρ_t/dt = -i (H_t ρ_t - ρ_t H_t)` on `[0, τ]`. -/
  hasDeriv : ∀ t ∈ Set.Icc 0 τ,
    HasDerivAt ρ (-Complex.I • (model.hamiltonian t * ρ t - ρ t * model.hamiltonian t)) t
  /-- Hopping amplitudes are continuous on `[0, τ]`. -/
  hopping_cont : ∀ i j, ContinuousOn (fun t ↦ model.hopping t i j) (Set.Icc 0 τ)

end Dynamics

/-! ### 5. Euclidean Lattice Geometry -/

section LatticeGeometry

variable {D : ℕ}

/-- Open Euclidean ball `i[r] = {j ∈ Λ | ‖i - j‖ < r}` around `i ∈ Λ`. -/
def siteBall (Λ : Finset (EuclideanSpace ℝ (Fin D)))
    (i : EuclideanSpace ℝ (Fin D)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin D)) :=
  Λ.filter fun j ↦ dist i j < r

lemma siteBall_def (Λ : Finset (EuclideanSpace ℝ (Fin D)))
    (i : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    siteBall Λ i r = Λ.filter fun j ↦ dist i j < r := by
  rfl

@[simp, grind =]
lemma mem_siteBall_iff {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    {i j : EuclideanSpace ℝ (Fin D)} {r : ℝ} :
    j ∈ siteBall Λ i r ↔ j ∈ Λ ∧ dist i j < r := by
  simp [siteBall_def]

/-- Spherical lattice shell `i[r + 1] \ i[r] = {j ∈ Λ | r ≤ ‖i - j‖ < r + 1}`. -/
def siteShell (Λ : Finset (EuclideanSpace ℝ (Fin D)))
    (i : EuclideanSpace ℝ (Fin D)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin D)) :=
  siteBall Λ i (r + 1) \ siteBall Λ i r

lemma siteShell_def (Λ : Finset (EuclideanSpace ℝ (Fin D)))
    (i : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    siteShell Λ i r = siteBall Λ i (r + 1) \ siteBall Λ i r := by
  rfl

@[simp, grind =]
lemma mem_siteShell_iff {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    {i j : EuclideanSpace ℝ (Fin D)} {r : ℝ} :
    j ∈ siteShell Λ i r ↔ j ∈ Λ ∧ r ≤ dist i j ∧ dist i j < r + 1 := by
  simp only [siteShell_def, Finset.mem_sdiff, mem_siteBall_iff, not_and, not_lt]
  exact ⟨fun ⟨⟨hj, hlt⟩, hle⟩ ↦ ⟨hj, hle hj, hlt⟩,
    fun ⟨hj, hle, hlt⟩ ↦ ⟨⟨hj, hlt⟩, fun _ ↦ hle⟩⟩

/-- Unit minimum lattice spacing: distinct sites `i ≠ j` in `Λ` have `‖i - j‖ ≥ 1`. -/
def IsUnitSpacedLattice (Λ : Finset (EuclideanSpace ℝ (Fin D))) : Prop :=
  ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → 1 ≤ dist i j

@[simp, grind =]
lemma isUnitSpacedLattice_iff (Λ : Finset (EuclideanSpace ℝ (Fin D))) :
    IsUnitSpacedLattice Λ ↔ ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → 1 ≤ dist i j := by
  rfl

/-- Surface-area shell bound: for all `i ∈ Λ` and integer radii `ℓ ≥ 1`,
`|i[ℓ + 1] \ i[ℓ]| ≤ γ ℓ^{D - 1}`. -/
def HasShellBound (Λ : Finset (EuclideanSpace ℝ (Fin D))) (D : ℕ) (γ : ℝ) : Prop :=
  ∀ i ∈ Λ, ∀ ℓ : ℕ, 1 ≤ ℓ →
    ((siteShell Λ i (ℓ : ℝ)).card : ℝ) ≤ γ * (ℓ : ℝ) ^ (D - 1 : ℕ)

@[simp, grind =]
lemma hasShellBound_iff (Λ : Finset (EuclideanSpace ℝ (Fin D))) (γ : ℝ) :
    HasShellBound Λ D γ ↔
      ∀ i ∈ Λ, ∀ ℓ : ℕ, 1 ≤ ℓ →
        ((siteShell Λ i (ℓ : ℝ)).card : ℝ) ≤ γ * (ℓ : ℝ) ^ (D - 1 : ℕ) := by
  rfl

/-- Minimum Euclidean distance `d_{XY} = min_{i ∈ X, j ∈ Y} ‖i - j‖` between nonempty site sets
`X` and `Y`. -/
def regionDist {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (X Y : Finset Λ) (hX : X.Nonempty) (hY : Y.Nonempty) : ℝ :=
  (X ×ˢ Y).inf' (hX.product hY) fun p ↦ dist p.1.1 p.2.1

lemma regionDist_def {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (X Y : Finset Λ) (hX : X.Nonempty) (hY : Y.Nonempty) :
    regionDist X Y hX hY = (X ×ˢ Y).inf' (hX.product hY) fun p ↦ dist p.1.1 p.2.1 := by
  rfl

lemma regionDist_le {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    {X Y : Finset Λ} (hX : X.Nonempty) (hY : Y.Nonempty) {i j : Λ} (hi : i ∈ X) (hj : j ∈ Y) :
    regionDist X Y hX hY ≤ dist i.1 j.1 := by
  rw [regionDist_def, Finset.inf'_le_iff]
  exact ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, le_rfl⟩

lemma one_le_regionDist {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ : IsUnitSpacedLattice Λ) {X Y : Finset Λ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdisj : Disjoint X Y) :
    1 ≤ regionDist X Y hX hY := by
  rw [regionDist_def]
  refine Finset.le_inf' (hX.product hY) _ fun p hp ↦ ?_
  rcases Finset.mem_product.1 hp with ⟨hi, hj⟩
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hne : a ≠ b := fun h ↦ by
    subst h
    exact (Finset.disjoint_left.1 hdisj hi) hj
  exact hΛ a ha b hb hne

end LatticeGeometry

end Papers.arxiv_2307_01059
