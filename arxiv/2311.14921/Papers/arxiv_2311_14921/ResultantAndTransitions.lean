module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng Xiong, Haiping Hu, "Graph
   Morphology of Non-Hermitian Bands", arXiv:2311.14921 (v1), https://arxiv.org/abs/2311.14921.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.PlaneMap
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2311_14921.Defs

/-!
# Euler-Graph Topology, Resultants, Sylvester Matrices, and Spectral-Graph Transitions

Formalization of the Euler-graph topology, resultant characterization of endpoints and
coincident-endpoint transitions, Sylvester matrix theory (including the localized erratum on the
strict-inequality entrywise formula), and the three elementary spectral-graph transition models
from Yuncheng Xiong and Haiping Hu, *Graph Morphology of Non-Hermitian Bands*
(`arXiv:2311.14921v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_14921

open Polynomial Complex Matrix CombinatorialMap

/-! ### Euler-Graph Topology -/

/-- Euler's formula `n_V - n_E + n_F = 2` for any connected spherical/planar ribbon graph
modeling a non-Bloch spectral graph. -/
theorem euler_formula_spectralGraph (S : SphericalGraph) :
    (S.map.vertexCount : ℤ) - (S.map.edgeCount : ℤ) + (S.map.faceCount : ℤ) = 2 := by
  have h := S.euler_formula; omega

/-- Under any spectral-graph transition between two spherical ribbon graphs, the changes in
vertex, edge, and face counts satisfy `δn_V - δn_E + δn_F = 0`. -/
theorem euler_transition_delta (S₁ S₂ : SphericalGraph) :
    ((S₂.map.vertexCount : ℤ) - (S₁.map.vertexCount : ℤ)) -
      ((S₂.map.edgeCount : ℤ) - (S₁.map.edgeCount : ℤ)) +
      ((S₂.map.faceCount : ℤ) - (S₁.map.faceCount : ℤ)) = 0 := by
  have h₁ := euler_formula_spectralGraph S₁
  have h₂ := euler_formula_spectralGraph S₂
  omega

/-- Shifted characteristic polynomial `β³ (H(β) - E)` for the model
`H(β) = β⁻³ + 0.99 β⁻² + 0.1 β² - 0.44 β³`. -/
noncomputable def fig3Poly (E : ℂ) : ℂ[X] :=
  C (-(11 / 25 : ℂ)) * X ^ 6 + C (1 / 10 : ℂ) * X ^ 5 - C E * X ^ 3 +
    C (99 / 100 : ℂ) * X + 1

lemma fig3Poly_def (E : ℂ) :
    fig3Poly E =
      C (-(11 / 25 : ℂ)) * X ^ 6 + C (1 / 10 : ℂ) * X ^ 5 - C E * X ^ 3 +
        C (99 / 100 : ℂ) * X + 1 := by
  rfl

/-- `fig3Poly E` has degree `6` for every complex energy `E`. -/
theorem fig3Poly_natDegree (E : ℂ) : (fig3Poly E).natDegree = 6 := by
  rw [fig3Poly_def]
  have hlead : (C (-(11 / 25 : ℂ)) * X ^ 6 : ℂ[X]).natDegree = 6 :=
    Polynomial.natDegree_C_mul_X_pow 6 (-(11 / 25 : ℂ)) (by norm_num)
  have hrest :
      (C (1 / 10 : ℂ) * X ^ 5 - C E * X ^ 3 + C (99 / 100 : ℂ) * X + 1 : ℂ[X]).natDegree <
        (C (-(11 / 25 : ℂ)) * X ^ 6 : ℂ[X]).natDegree := by
    rw [hlead]; compute_degree!
  rw [show C (-(11 / 25 : ℂ)) * X ^ 6 + C (1 / 10 : ℂ) * X ^ 5 - C E * X ^ 3 +
        C (99 / 100 : ℂ) * X + 1 =
      C (-(11 / 25 : ℂ)) * X ^ 6 +
        (C (1 / 10 : ℂ) * X ^ 5 - C E * X ^ 3 + C (99 / 100 : ℂ) * X + 1) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest, hlead]

/-- A spherical spectral graph with `n_V = 7` vertices and `n_E = 7` edges encloses `n_F = 2`
faces (one interior loop and the outer face). -/
theorem fig3_euler_faceCount (S : SphericalGraph)
    (hV : S.map.vertexCount = 7) (hE : S.map.edgeCount = 7) :
    S.map.faceCount = 2 := by
  have h := S.euler_formula; omega

/-- For a UVY or PT-like transition `G(2, 1) → G(4, 3)`, the Euler count changes are
`δn_V = 2`, `δn_E = 2`, and `δn_F = 0`. -/
theorem uvy_ptLike_transition_delta (S₁ S₂ : SphericalGraph)
    (hV₁ : S₁.map.vertexCount = 2) (hE₁ : S₁.map.edgeCount = 1)
    (hV₂ : S₂.map.vertexCount = 4) (hE₂ : S₂.map.edgeCount = 3) :
    (S₂.map.vertexCount : ℤ) - S₁.map.vertexCount = 2 ∧
      (S₂.map.edgeCount : ℤ) - S₁.map.edgeCount = 2 ∧
      (S₂.map.faceCount : ℤ) - S₁.map.faceCount = 0 := by
  have h₁ := S₁.euler_formula; have h₂ := S₂.euler_formula; omega

/-- For a self-crossing transition `G(2, 1) → G(3, 3)`, the Euler count changes are
`δn_V = 1`, `δn_E = 2`, and `δn_F = 1`, creating one additional spectral loop. -/
theorem selfCrossing_transition_delta (S₁ S₂ : SphericalGraph)
    (hV₁ : S₁.map.vertexCount = 2) (hE₁ : S₁.map.edgeCount = 1)
    (hV₂ : S₂.map.vertexCount = 3) (hE₂ : S₂.map.edgeCount = 3) :
    (S₂.map.vertexCount : ℤ) - S₁.map.vertexCount = 1 ∧
      (S₂.map.edgeCount : ℤ) - S₁.map.edgeCount = 2 ∧
      (S₂.map.faceCount : ℤ) - S₁.map.faceCount = 1 := by
  have h₁ := S₁.euler_formula; have h₂ := S₂.euler_formula; omega

/-! ### Resultants and Sylvester Matrices -/

/-- Root-product formula for the resultant of two nonzero polynomials over an algebraically closed
field: `Res(f, g) = lc(f)^{deg g} lc(g)^{deg f} ∏_{α, β} (α - β)`. -/
theorem resultant_eq_prod_roots {K : Type*} [Field K] [IsAlgClosed K]
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    Polynomial.resultant f g =
      f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun p => p.1 - p.2).prod := by
  have hlc_f : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hlc_g : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  let f₀ : K[X] := C f.leadingCoeff⁻¹ * f
  let g₀ : K[X] := C g.leadingCoeff⁻¹ * g
  have hf_eq : f = C f.leadingCoeff * f₀ := by
    simp [f₀, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_f]
  have hg_eq : g = C g.leadingCoeff * g₀ := by
    simp [g₀, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_g]
  have hf₀_monic : f₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_f
  have hg₀_monic : g₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_g
  have hf₀_deg : f₀.natDegree = f.natDegree := by
    simp [f₀, Polynomial.natDegree_C_mul (inv_ne_zero hlc_f)]
  have hg₀_deg : g₀.natDegree = g.natDegree := by
    simp [g₀, Polynomial.natDegree_C_mul (inv_ne_zero hlc_g)]
  have hf₀_roots : f₀.roots = f.roots := by
    simp [f₀, Polynomial.roots_C_mul f (inv_ne_zero hlc_f)]
  have hg₀_roots : g₀.roots = g.roots := by
    simp [g₀, Polynomial.roots_C_mul g (inv_ne_zero hlc_g)]
  calc
    Polynomial.resultant f g
        = Polynomial.resultant (C f.leadingCoeff * f₀) (C g.leadingCoeff * g₀)
            f.natDegree g.natDegree := by
          conv_lhs => rw [hf_eq, hg_eq]
          simp [Polynomial.natDegree_C_mul hlc_f, Polynomial.natDegree_C_mul hlc_g,
            hf₀_deg, hg₀_deg]
    _ = f.leadingCoeff ^ g.natDegree *
          Polynomial.resultant f₀ (C g.leadingCoeff * g₀) f.natDegree g.natDegree := by
          rw [Polynomial.resultant_C_mul_left]
    _ = f.leadingCoeff ^ g.natDegree *
          (g.leadingCoeff ^ f.natDegree * Polynomial.resultant f₀ g₀ f.natDegree g.natDegree) := by
          rw [Polynomial.resultant_C_mul_right]
    _ = f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree *
          Polynomial.resultant f₀ g₀ f₀.natDegree g₀.natDegree := by
          rw [hf₀_deg, hg₀_deg, mul_assoc]
    _ = f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree *
          ((f.roots ×ˢ g.roots).map fun p => p.1 - p.2).prod := by
          rw [Polynomial.resultant_eq_prod_roots_sub f₀ g₀ hf₀_monic hg₀_monic
            (IsAlgClosed.splits f₀) (IsAlgClosed.splits g₀), hf₀_roots, hg₀_roots]

/-- The resultant of two nonzero polynomials over an algebraically closed field vanishes if and
only if they share a common root. -/
theorem resultant_eq_zero_iff_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    Polynomial.resultant f g = 0 ↔ ∃ z : K, f.IsRoot z ∧ g.IsRoot z := by
  rw [resultant_eq_prod_roots hf hg]
  have hlc_f : f.leadingCoeff ^ g.natDegree ≠ 0 :=
    pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hlc_g : g.leadingCoeff ^ f.natDegree ≠ 0 :=
    pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hg)
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hlc_f, or_iff_right hlc_g,
    Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨⟨α, β⟩, hmem, hsub⟩
    rw [Multiset.mem_product, Polynomial.mem_roots hf, Polynomial.mem_roots hg] at hmem
    have hαβ : α = β := sub_eq_zero.mp hsub
    exact ⟨α, hmem.1, hαβ ▸ hmem.2⟩
  · rintro ⟨z, hfz, hgz⟩
    exact ⟨(z, z), Multiset.mem_product.mpr
      ⟨(Polynomial.mem_roots hf).mpr hfz, (Polynomial.mem_roots hg).mpr hgz⟩, sub_self z⟩

/-- Row-oriented descending-power Sylvester matrix of size `(m + n) × (m + n)` for polynomials
`f` (degree bound `n`) and `g` (degree bound `m`), with inclusive bounds retaining `f₀` and `g₀`. -/
def sylvesterPaper {R : Type*} [CommRing R] (f g : R[X]) (n m : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun i j =>
    if (i : ℕ) < m then
      if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + n then f.coeff (n + (i : ℕ) - (j : ℕ)) else 0
    else
      if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + m then g.coeff ((i : ℕ) - (j : ℕ)) else 0

@[simp]
lemma sylvesterPaper_apply {R : Type*} [CommRing R] (f g : R[X]) (n m : ℕ)
    (i j : Fin (m + n)) :
    sylvesterPaper f g n m i j =
      if (i : ℕ) < m then
        if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + n then f.coeff (n + (i : ℕ) - (j : ℕ)) else 0
      else
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + m then g.coeff ((i : ℕ) - (j : ℕ)) else 0 := by
  rfl

/-- `sylvesterPaper f g n m` is the transpose of Mathlib's `Polynomial.sylvester f g n m`
conjugated by index reversal (after identifying `Fin (n + m) ≃ Fin (m + n)`). -/
private lemma sylvesterPaper_eq_transpose_reindex {R : Type*} [CommRing R] (f g : R[X]) (n m : ℕ) :
    sylvesterPaper f g n m =
      (Polynomial.sylvester f g n m)ᵀ.reindex
        ((finCongr (add_comm n m)).trans Fin.revPerm)
        ((finCongr (add_comm n m)).trans Fin.revPerm) := by
  ext i j
  rw [sylvesterPaper_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  set i' : Fin (n + m) := ((finCongr (add_comm n m)).trans Fin.revPerm).symm i
  set j' : Fin (n + m) := ((finCongr (add_comm n m)).trans Fin.revPerm).symm j
  have hrev_i : (i' : ℕ) = m + n - 1 - (i : ℕ) := by
    simp [i', Fin.revPerm_symm, Fin.val_rev]; omega
  have hrev_j : (j' : ℕ) = m + n - 1 - (j : ℕ) := by
    simp [j', Fin.revPerm_symm, Fin.val_rev]; omega
  rw [Polynomial.sylvester, Matrix.of_apply]
  clear_value i'
  revert hrev_i
  induction i' using Fin.addCases with
  | left a =>
    intro hrev_i
    have hval_a : (a : ℕ) = m + n - 1 - (i : ℕ) := by simpa using hrev_i
    have hi_ge : ¬ (i : ℕ) < m := by have := a.isLt; omega
    rw [ite_eq_right_iff.mpr (fun h => (hi_ge h).elim), Fin.addCases_left]
    simp only [Set.mem_Icc]
    split_ifs <;> first | (congr 1; omega) | omega | rfl
  | right b =>
    intro hrev_i
    have hval_b : n + (b : ℕ) = m + n - 1 - (i : ℕ) := by simpa using hrev_i
    have hi_lt : (i : ℕ) < m := by omega
    rw [ite_eq_left_iff.mpr (fun h => (h hi_lt).elim), Fin.addCases_right]
    simp only [Set.mem_Icc]
    split_ifs <;> first | (congr 1; omega) | omega | rfl

/-- For any degree bounds `n, m`, the determinant of `sylvesterPaper f g n m` equals
`Polynomial.resultant f g n m`. -/
theorem det_sylvesterPaper_eq_resultant_of_deg {R : Type*} [CommRing R]
    (f g : R[X]) (n m : ℕ) :
    (sylvesterPaper f g n m).det = Polynomial.resultant f g n m := by
  rw [sylvesterPaper_eq_transpose_reindex, Matrix.det_reindex_self, Matrix.det_transpose,
    Polynomial.resultant]

/-- The determinant of the repaired Sylvester matrix `sylvesterPaper f g f.natDegree g.natDegree`
equals `Polynomial.resultant f g`. -/
theorem det_sylvesterPaper_eq_resultant {R : Type*} [CommRing R] (f g : R[X]) :
    (sylvesterPaper f g f.natDegree g.natDegree).det = Polynomial.resultant f g :=
  det_sylvesterPaper_eq_resultant_of_deg f g f.natDegree g.natDegree

/-- Literal entrywise Sylvester matrix from the source paper's Supplemental Material, using strict
inequalities `0 ≤ j - i < n` and `0 < i - j ≤ m` (1-indexed), which drops `f₀` and `g₀`. -/
def sylvesterPaperLiteral {R : Type*} [CommRing R] (f g : R[X]) (n m : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun i j =>
    if (i : ℕ) < m then
      if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + n then f.coeff (n + (i : ℕ) - (j : ℕ)) else 0
    else
      if (j : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + m then g.coeff ((i : ℕ) - (j : ℕ)) else 0

@[simp]
lemma sylvesterPaperLiteral_apply {R : Type*} [CommRing R] (f g : R[X]) (n m : ℕ)
    (i j : Fin (m + n)) :
    sylvesterPaperLiteral f g n m i j =
      if (i : ℕ) < m then
        if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + n then f.coeff (n + (i : ℕ) - (j : ℕ)) else 0
      else
        if (j : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + m then g.coeff ((i : ℕ) - (j : ℕ)) else 0 := by
  rfl

/-- Erratum counterexample: for `f = X - 1` and `g = X - 2` over `ℂ`, the literal
strict-inequality Sylvester matrix has determinant `0`, whereas `Polynomial.resultant f g = -1`. -/
theorem sylvesterPaperLiteral_counterexample :
    (sylvesterPaperLiteral (X - 1 : ℂ[X]) (X - 2 : ℂ[X]) 1 1).det = 0 ∧
      Polynomial.resultant (X - 1 : ℂ[X]) (X - 2 : ℂ[X]) = -1 := by
  constructor
  · rw [Matrix.det_fin_two]; simp [sylvesterPaperLiteral_apply]
  · have hf : (X - 1 : ℂ[X]) = X - C (1 : ℂ) := by rw [map_one]
    have hg : (X - 2 : ℂ[X]) = X - C (2 : ℂ) := by rw [map_ofNat]
    rw [hf, hg]
    have hdeg1 : (X - C (1 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C (1 : ℂ)
    have hdeg2 : (X - C (2 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C (2 : ℂ)
    change Polynomial.resultant (X - C (1 : ℂ)) (X - C (2 : ℂ))
      (X - C (1 : ℂ)).natDegree (X - C (2 : ℂ)).natDegree = -1
    rw [hdeg1, hdeg2, Polynomial.resultant_X_sub_C_left
      (g := X - C (2 : ℂ)) (n := 1) (r := (1 : ℂ)) hdeg2.le]
    simp; norm_num

/-! ### Endpoints and Coincident-Endpoint Transitions -/

/-- A root `β` of a nonzero polynomial `P` has multiplicity at least `2` if and only if it is a
common root of `P` and `P.derivative`. -/
private lemma two_le_rootMultiplicity_iff {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) (β : K) :
    2 ≤ P.rootMultiplicity β ↔ P.IsRoot β ∧ P.derivative.IsRoot β := by
  rw [Polynomial.le_rootMultiplicity_iff hP]
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨by simp [Polynomial.IsRoot], ?_⟩
    simp [Polynomial.IsRoot, Polynomial.derivative_mul, Polynomial.derivative_pow]
  · rintro ⟨hroot, hderiv⟩
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hQ : Q.IsRoot β := by
      have hd : ((X - C β) * Q).derivative.eval β = 0 := hderiv
      simpa [Polynomial.IsRoot, Polynomial.derivative_mul] using hd
    obtain ⟨R, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ
    exact ⟨R, by ring⟩

/-- For any complex polynomial `P` of degree at least `1`, `Res(P, P') = 0` if and only if `P`
has a root of multiplicity at least `2`. -/
theorem endpoint_resultant_eq_zero_iff {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) :
    Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) = 0 ↔
      ∃ β : ℂ, 2 ≤ P.rootMultiplicity β := by
  have hP : P ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hcoeff_ne : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
    have hcast : ((P.natDegree - 1 : ℕ) : ℂ) + 1 = (P.natDegree : ℂ) := by
      rw [Nat.cast_sub hdeg, Nat.cast_one, sub_add_cancel]
    rw [hcast]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (Nat.cast_ne_zero.mpr (by omega))
  have hP'_ne : P.derivative ≠ 0 := fun h0 => hcoeff_ne (by simp [h0])
  have hP'_deg : P.derivative.natDegree = P.natDegree - 1 :=
    le_antisymm (Polynomial.natDegree_derivative_le P)
      (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  rw [← hP'_deg]
  change Polynomial.resultant P P.derivative = 0 ↔ _
  rw [resultant_eq_zero_iff_common_root hP hP'_ne]
  exact exists_congr fun β => (two_le_rootMultiplicity_iff hP β).symm

/-- If `P` has a degenerate root `β` at the `p`-th and `(p+1)`-th sorted root moduli, then `P`
lies on the spectral graph and its endpoint resultant vanishes. -/
theorem endpoint_in_spectralGraph_implies_resultant_zero {p : ℕ} {P : ℂ[X]}
    (hp : 1 ≤ p) (hdeg : p < P.natDegree) {β : ℂ}
    (hβ : 2 ≤ P.rootMultiplicity β)
    (hnorm₁ : ‖β‖ = nthRootNorm P (p - 1)) (hnorm₂ : ‖β‖ = nthRootNorm P p) :
    InSpectralGraph p P ∧
      Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) = 0 :=
  ⟨(inSpectralGraph_iff p P).mpr ⟨hp, hdeg, hnorm₁.symm.trans hnorm₂⟩,
    (endpoint_resultant_eq_zero_iff (by omega)).mpr ⟨β, hβ⟩⟩

/-- Nested-resultant transition criterion: for a resultant polynomial `fRes` of degree at least `1`,
`Res_E(fRes, ∂_E fRes) = 0` if and only if `fRes` has a repeated root `E` (coincident endpoints). -/
theorem transition_nested_resultant_eq_zero_iff {fRes : ℂ[X]} (hdeg : 1 ≤ fRes.natDegree) :
    Polynomial.resultant fRes fRes.derivative fRes.natDegree (fRes.natDegree - 1) = 0 ↔
      ∃ E : ℂ, 2 ≤ fRes.rootMultiplicity E :=
  endpoint_resultant_eq_zero_iff hdeg

/-- If every complex root of a nonzero polynomial `P` has modulus `r`, then `sortedRootNorms P`
is the constant list `List.replicate P.natDegree r`. -/
private lemma sortedRootNorms_eq_replicate_of_all_norm_eq {P : ℂ[X]} (hP : P ≠ 0) {r : ℝ}
    (h : ∀ z : ℂ, P.IsRoot z → ‖z‖ = r) :
    sortedRootNorms P = List.replicate P.natDegree r := by
  rw [List.eq_replicate_iff]
  refine ⟨length_sortedRootNorms P, fun x hx => ?_⟩
  rcases (mem_sortedRootNorms_iff hP).mp hx with ⟨z, hz, rfl⟩
  exact h z hz

/-! ### Elementary Transition Model 1: UVY and PT-Like Transitions -/

/-- Shifted characteristic polynomial `β² (H(β) - E) = β³ - E β² + α β + 1` for the single-band
model `H(β) = β + α / β + 1 / β²` (`p = 2, q = 1`). -/
noncomputable def uvyPoly (α E : ℂ) : ℂ[X] :=
  X ^ 3 - C E * X ^ 2 + C α * X + 1

lemma uvyPoly_def (α E : ℂ) :
    uvyPoly α E = X ^ 3 - C E * X ^ 2 + C α * X + 1 := by
  rfl

/-- `uvyPoly α E` is monic of degree `3`. -/
theorem uvyPoly_natDegree (α E : ℂ) : (uvyPoly α E).natDegree = 3 := by
  rw [uvyPoly_def]
  have h1 : (X ^ 3 : ℂ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (-C E * X ^ 2 + C α * X + 1 : ℂ[X]).natDegree < (X ^ 3 : ℂ[X]).natDegree := by
    rw [h1]; compute_degree!
  rw [show X ^ 3 - C E * X ^ 2 + C α * X + 1 = X ^ 3 + (-C E * X ^ 2 + C α * X + 1) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

/-- Exact closed form of the endpoint resultant `f_Res(E, α) = Res_β(uvyPoly α E, ∂_β uvyPoly α E)`
for the UVY / PT-like model. -/
theorem uvy_fRes_eq (α E : ℂ) :
    Polynomial.resultant (uvyPoly α E) (uvyPoly α E).derivative 3 2 =
      -(4 * E ^ 3 + α ^ 2 * E ^ 2 - 18 * α * E - 4 * α ^ 3 - 27) := by
  have hndeg : (uvyPoly α E).natDegree = 3 := uvyPoly_natDegree α E
  have hdeg : (uvyPoly α E).degree = 3 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hndeg), hndeg]; rfl
  have hres := Polynomial.resultant_deriv (f := uvyPoly α E) (by rw [hdeg]; decide)
  rw [hndeg] at hres
  have hc0 : (uvyPoly α E).coeff 0 = 1 := by simp [uvyPoly_def, Polynomial.coeff_X_pow]
  have hc1 : (uvyPoly α E).coeff 1 = α := by
    simp [uvyPoly_def, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hc2 : (uvyPoly α E).coeff 2 = -E := by
    simp [uvyPoly_def, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hc3 : (uvyPoly α E).coeff 3 = 1 := by
    simp [uvyPoly_def, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hlead : (uvyPoly α E).leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hndeg, hc3]
  rw [hres, hlead, Polynomial.discr_of_degree_eq_three hdeg, hc0, hc1, hc2, hc3]
  norm_num; ring

/-- The endpoint resultant polynomial `f_Res(·, α)` as a cubic polynomial in `E`. -/
noncomputable def uvyFResPoly (α : ℂ) : ℂ[X] :=
  -(C 4 * X ^ 3 + C (α ^ 2) * X ^ 2 - C (18 * α) * X - C (4 * α ^ 3 + 27))

lemma uvyFResPoly_def (α : ℂ) :
    uvyFResPoly α =
      -(C 4 * X ^ 3 + C (α ^ 2) * X ^ 2 - C (18 * α) * X - C (4 * α ^ 3 + 27)) := by
  rfl

/-- Evaluating `uvyFResPoly α` at `E` recovers `Res_β(uvyPoly α E, ∂_β uvyPoly α E)`. -/
theorem uvyFResPoly_eval (α E : ℂ) :
    (uvyFResPoly α).eval E = Polynomial.resultant (uvyPoly α E) (uvyPoly α E).derivative 3 2 := by
  rw [uvyFResPoly_def, uvy_fRes_eq]; simp; ring

/-- `uvyFResPoly α` has degree `3` for every parameter `α`. -/
theorem uvyFResPoly_natDegree (α : ℂ) : (uvyFResPoly α).natDegree = 3 := by
  rw [uvyFResPoly_def, Polynomial.natDegree_neg]
  have h1 : (C (4 : ℂ) * X ^ 3 : ℂ[X]).natDegree = 3 :=
    Polynomial.natDegree_C_mul_X_pow 3 (4 : ℂ) (by norm_num)
  have h2 :
      (C (α ^ 2) * X ^ 2 - C (18 * α) * X - C (4 * α ^ 3 + 27) : ℂ[X]).natDegree <
        (C (4 : ℂ) * X ^ 3 : ℂ[X]).natDegree := by
    rw [h1]; compute_degree!
  rw [show C (4 : ℂ) * X ^ 3 + C (α ^ 2) * X ^ 2 - C (18 * α) * X - C (4 * α ^ 3 + 27) =
      C (4 : ℂ) * X ^ 3 + (C (α ^ 2) * X ^ 2 - C (18 * α) * X - C (4 * α ^ 3 + 27)) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

/-- At the PT-like transition `α = 3`, `uvyFResPoly 3` factors with a double root at `E = -3`. -/
theorem ptLike_fRes_factor :
    uvyFResPoly 3 = -((X + 3) ^ 2 * (C 4 * X - 15)) := by
  rw [uvyFResPoly_def]
  rw [show (3 : ℂ) ^ 2 = 9 by norm_num, show 18 * (3 : ℂ) = 54 by norm_num,
    show 4 * (3 : ℂ) ^ 3 + 27 = 135 by norm_num]
  simp only [map_ofNat]; ring

/-- At the PT-like transition `α = 3`, the nested resultant vanishes with coincident endpoint
`E = -3`. -/
theorem ptLike_nested_resultant_zero :
    Polynomial.resultant (uvyFResPoly 3) (uvyFResPoly 3).derivative 3 2 = 0 ∧
      2 ≤ (uvyFResPoly 3).rootMultiplicity (-3) := by
  have hdeg : (uvyFResPoly 3).natDegree = 3 := uvyFResPoly_natDegree 3
  have hne : uvyFResPoly 3 ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hmult : 2 ≤ (uvyFResPoly 3).rootMultiplicity (-3) := by
    rw [Polynomial.le_rootMultiplicity_iff hne, ptLike_fRes_factor]
    refine ⟨-(C 4 * X - 15), ?_⟩
    simp only [map_neg, map_ofNat, sub_neg_eq_add]; ring
  refine ⟨?_, hmult⟩
  have hiff := transition_nested_resultant_eq_zero_iff (fRes := uvyFResPoly 3) (by omega)
  rw [hdeg] at hiff
  exact hiff.mpr ⟨-3, hmult⟩

/-- At the PT-like transition `(α, E) = (3, -3)`, the characteristic polynomial collapses to a
triple root `(X + 1) ^ 3`, and `-3` lies on the spectral graph. -/
theorem ptLike_triple_root :
    uvyPoly 3 (-3) = (X + 1) ^ 3 ∧ (-3 : ℂ) ∈ spectralGraph 2 (uvyPoly 3) := by
  have hfac : uvyPoly 3 (-3) = (X + 1) ^ 3 := by
    rw [uvyPoly_def]; simp only [map_neg, map_ofNat]; ring
  refine ⟨hfac, ?_⟩
  rw [mem_spectralGraph_iff, inSpectralGraph_iff]
  have hdeg : (uvyPoly 3 (-3)).natDegree = 3 := uvyPoly_natDegree 3 (-3)
  have hne : uvyPoly 3 (-3) ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hnorms : sortedRootNorms (uvyPoly 3 (-3)) = List.replicate 3 1 := by
    rw [← hdeg]
    apply sortedRootNorms_eq_replicate_of_all_norm_eq hne
    intro z hz
    rw [Polynomial.IsRoot, hfac] at hz
    have hz1 : z + 1 = 0 := by simpa using hz
    have hz' : z = -1 := by linear_combination hz1
    simp [hz']
  refine ⟨by omega, by omega, ?_⟩
  simp [nthRootNorm_def, hnorms]

/-- At the UVY cusp transition `α = -1`, `E = 1` produces a double root `1` and a simple root `-1`
(all three of modulus `1`), lies on the spectral graph, and is a root of `uvyFResPoly (-1)`. -/
theorem uvy_cusp_factor :
    uvyPoly (-1) 1 = (X - 1) ^ 2 * (X + 1) ∧
      (1 : ℂ) ∈ spectralGraph 2 (uvyPoly (-1)) ∧
      (uvyFResPoly (-1)).eval 1 = 0 := by
  have hfac : uvyPoly (-1) 1 = (X - 1) ^ 2 * (X + 1) := by
    rw [uvyPoly_def]; simp only [map_neg, map_one]; ring
  refine ⟨hfac, ?_, by rw [uvyFResPoly_def]; simp; norm_num⟩
  rw [mem_spectralGraph_iff, inSpectralGraph_iff]
  have hdeg : (uvyPoly (-1) 1).natDegree = 3 := uvyPoly_natDegree (-1) 1
  have hne : uvyPoly (-1) 1 ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hnorms : sortedRootNorms (uvyPoly (-1) 1) = List.replicate 3 1 := by
    rw [← hdeg]
    apply sortedRootNorms_eq_replicate_of_all_norm_eq hne
    intro z hz
    rw [Polynomial.IsRoot, hfac] at hz
    rcases mul_eq_zero.mp (by simpa using hz : (z - 1) ^ 2 * (z + 1) = 0) with h1 | h2
    · have hz1 : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
      simp [hz1]
    · have hz2 : z = -1 := by linear_combination h2
      simp [hz2]
  refine ⟨by omega, by omega, ?_⟩
  simp [nthRootNorm_def, hnorms]

/-- At the UVY cusp `α = -1`, the nested resultant does not vanish, confirming that the UVY
transition is a modulus-collision cusp rather than a coincident-endpoint transition. -/
theorem uvy_fRes_simple_at_cusp :
    Polynomial.resultant (uvyFResPoly (-1)) (uvyFResPoly (-1)).derivative 3 2 ≠ 0 := by
  have hndeg : (uvyFResPoly (-1)).natDegree = 3 := uvyFResPoly_natDegree (-1)
  have hdeg : (uvyFResPoly (-1)).degree = 3 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hndeg), hndeg]; rfl
  have hres := Polynomial.resultant_deriv (f := uvyFResPoly (-1)) (by rw [hdeg]; decide)
  rw [hndeg] at hres
  have hpoly : uvyFResPoly (-1) = -(C 4 * X ^ 3 + X ^ 2 + C 18 * X - C 23) := by
    rw [uvyFResPoly_def]
    rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, show 18 * (-1 : ℂ) = -18 by norm_num,
      show 4 * (-1 : ℂ) ^ 3 + 27 = 23 by norm_num]
    simp only [map_one, map_neg, map_ofNat]; ring
  have hc0 : (uvyFResPoly (-1)).coeff 0 = 23 := by rw [hpoly]; simp [Polynomial.coeff_X_pow]
  have hc1 : (uvyFResPoly (-1)).coeff 1 = -18 := by rw [hpoly]; simp [Polynomial.coeff_X_pow]
  have hc2 : (uvyFResPoly (-1)).coeff 2 = -1 := by rw [hpoly]; simp [Polynomial.coeff_X_pow]
  have hc3 : (uvyFResPoly (-1)).coeff 3 = -4 := by rw [hpoly]; simp [Polynomial.coeff_X_pow]
  have hlead : (uvyFResPoly (-1)).leadingCoeff = -4 := by rw [Polynomial.leadingCoeff, hndeg, hc3]
  rw [hres, hlead, Polynomial.discr_of_degree_eq_three hdeg, hc0, hc1, hc2, hc3]
  norm_num

/-! ### Elementary Transition Model 2: Self-Crossing Transition -/

/-- Shifted characteristic polynomial `β (H(β) - E) = β⁴ + 2 β³ + α β² - E β + 1` for the
self-crossing model `H(β) = β³ + 2 β² + α β + 1 / β` (`p = 1, q = 3`). -/
noncomputable def selfCrossingPoly (α E : ℂ) : ℂ[X] :=
  X ^ 4 + C 2 * X ^ 3 + C α * X ^ 2 - C E * X + 1

lemma selfCrossingPoly_def (α E : ℂ) :
    selfCrossingPoly α E = X ^ 4 + C 2 * X ^ 3 + C α * X ^ 2 - C E * X + 1 := by
  rfl

/-- `selfCrossingPoly α E` is monic of degree `4`. -/
theorem selfCrossingPoly_natDegree (α E : ℂ) : (selfCrossingPoly α E).natDegree = 4 := by
  rw [selfCrossingPoly_def]
  have h1 : (X ^ 4 : ℂ[X]).natDegree = 4 := Polynomial.natDegree_X_pow 4
  have h2 :
      (C 2 * X ^ 3 + C α * X ^ 2 - C E * X + 1 : ℂ[X]).natDegree < (X ^ 4 : ℂ[X]).natDegree := by
    rw [h1]; compute_degree!
  rw [show X ^ 4 + C 2 * X ^ 3 + C α * X ^ 2 - C E * X + 1 =
      X ^ 4 + (C 2 * X ^ 3 + C α * X ^ 2 - C E * X + 1) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

/-- At the self-crossing transition `(α, E) = (3, -2)`, the shifted characteristic polynomial
factors as `(X ^ 2 + X + 1) ^ 2` (two distinct double roots of modulus `1`), and `-2` lies on the
spectral graph. -/
theorem selfCrossing_transition_factor :
    selfCrossingPoly 3 (-2) = (X ^ 2 + X + 1) ^ 2 ∧
      (-2 : ℂ) ∈ spectralGraph 1 (selfCrossingPoly 3) ∧
      ∃ ω₁ ω₂ : ℂ, ω₁ ≠ ω₂ ∧ ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧
        (selfCrossingPoly 3 (-2)).rootMultiplicity ω₁ = 2 ∧
        (selfCrossingPoly 3 (-2)).rootMultiplicity ω₂ = 2 := by
  have hfac : selfCrossingPoly 3 (-2) = (X ^ 2 + X + 1) ^ 2 := by
    rw [selfCrossingPoly_def]; simp only [map_neg, map_ofNat]; ring
  have hdeg : (selfCrossingPoly 3 (-2)).natDegree = 4 := selfCrossingPoly_natDegree 3 (-2)
  have hne : selfCrossingPoly 3 (-2) ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hnorm_root : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → ‖z‖ = 1 := by
    intro z hz
    have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
    have hnorm3 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hz3, norm_one]
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have hmem : (-2 : ℂ) ∈ spectralGraph 1 (selfCrossingPoly 3) := by
    rw [mem_spectralGraph_iff, inSpectralGraph_iff]
    have hnorms : sortedRootNorms (selfCrossingPoly 3 (-2)) = List.replicate 4 1 := by
      rw [← hdeg]
      apply sortedRootNorms_eq_replicate_of_all_norm_eq hne
      intro z hz
      rw [Polynomial.IsRoot, hfac] at hz
      exact hnorm_root z (by simpa using hz)
    refine ⟨le_rfl, by omega, ?_⟩
    simp [nthRootNorm_def, hnorms]
  refine ⟨hfac, hmem, ?_⟩
  let ω₁ : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  let ω₂ : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hneω : ω₁ ≠ ω₂ := by
    intro heq
    have hdiff : Complex.I * (Real.sqrt 3 : ℂ) = 0 := by
      have : ω₁ - ω₂ = 0 := sub_eq_zero.mpr heq
      have hval : ω₁ - ω₂ = Complex.I * (Real.sqrt 3 : ℂ) := by simp [ω₁, ω₂]; ring
      exact hval ▸ this
    rcases mul_eq_zero.mp hdiff with hI | hrt
    · exact Complex.I_ne_zero hI
    · have : (Real.sqrt 3 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hrt
      linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  have hquad : (X ^ 2 + X + 1 : ℂ[X]) = (X - C ω₁) * (X - C ω₂) := by
    have hsum : ω₁ + ω₂ = -1 := by simp [ω₁, ω₂]; ring
    have hprod : ω₁ * ω₂ = 1 := by
      calc
        ω₁ * ω₂ = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by dsimp only [ω₁, ω₂]; ring
        _ = (1 - (-1) * 3) / 4 := by rw [Complex.I_sq, hsq3]
        _ = 1 := by norm_num
    symm
    calc
      (X - C ω₁) * (X - C ω₂) = X ^ 2 - C (ω₁ + ω₂) * X + C (ω₁ * ω₂) := by
        simp [map_add, map_mul]; ring
      _ = X ^ 2 + X + 1 := by rw [hsum, hprod]; simp
  have hω₁_root : ω₁ ^ 2 + ω₁ + 1 = 0 := by
    simpa using congr_arg (Polynomial.eval ω₁) hquad
  have hω₂_root : ω₂ ^ 2 + ω₂ + 1 = 0 := by
    simpa using congr_arg (Polynomial.eval ω₂) hquad
  have hfac' : selfCrossingPoly 3 (-2) = (X - C ω₁) ^ 2 * (X - C ω₂) ^ 2 := by
    rw [hfac, hquad, mul_pow]
  have hp1 : (X - C ω₁ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero ω₁
  have hp2 : (X - C ω₂ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero ω₂
  have hmul_ne : (X - C ω₁ : ℂ[X]) ^ 2 * (X - C ω₂) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp1) (pow_ne_zero 2 hp2)
  have hm₁ : (selfCrossingPoly 3 (-2)).rootMultiplicity ω₁ = 2 := by
    rw [hfac', Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C_pow,
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hp2 hp2),
      Polynomial.rootMultiplicity_X_sub_C]
    simp [hneω]
  have hm₂ : (selfCrossingPoly 3 (-2)).rootMultiplicity ω₂ = 2 := by
    rw [hfac', Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C_pow,
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hp1 hp1),
      Polynomial.rootMultiplicity_X_sub_C]
    simp [hneω.symm]
  exact ⟨ω₁, ω₂, hneω, hnorm_root ω₁ hω₁_root, hnorm_root ω₂ hω₂_root, hm₁, hm₂⟩

/-- The degree-4 endpoint resultant polynomial `f_Res(·, α)` in `E` for the self-crossing model
`selfCrossingPoly α E`. -/
noncomputable def selfCrossingFResPoly (α : ℂ) : ℂ[X] :=
  C (-27 : ℂ) * X ^ 4 + C (32 - 36 * α) * X ^ 3 +
    C (-4 * α ^ 3 + 4 * α ^ 2 + 144 * α - 24) * X ^ 2 +
    C (160 * α ^ 2 - 144 * α + 384) * X +
    C (16 * α ^ 4 - 16 * α ^ 3 - 128 * α ^ 2 + 576 * α - 176)

lemma selfCrossingFResPoly_def (α : ℂ) :
    selfCrossingFResPoly α =
      C (-27 : ℂ) * X ^ 4 + C (32 - 36 * α) * X ^ 3 +
        C (-4 * α ^ 3 + 4 * α ^ 2 + 144 * α - 24) * X ^ 2 +
        C (160 * α ^ 2 - 144 * α + 384) * X +
        C (16 * α ^ 4 - 16 * α ^ 3 - 128 * α ^ 2 + 576 * α - 176) := by
  rfl

/-- `selfCrossingFResPoly α` has degree `4` for every parameter `α`. -/
theorem selfCrossingFResPoly_natDegree (α : ℂ) : (selfCrossingFResPoly α).natDegree = 4 := by
  rw [selfCrossingFResPoly_def]
  have h1 : (C (-27 : ℂ) * X ^ 4 : ℂ[X]).natDegree = 4 :=
    Polynomial.natDegree_C_mul_X_pow 4 (-27 : ℂ) (by norm_num)
  have h2 :
      (C (32 - 36 * α) * X ^ 3 + C (-4 * α ^ 3 + 4 * α ^ 2 + 144 * α - 24) * X ^ 2 +
        C (160 * α ^ 2 - 144 * α + 384) * X +
        C (16 * α ^ 4 - 16 * α ^ 3 - 128 * α ^ 2 + 576 * α - 176) : ℂ[X]).natDegree <
        (C (-27 : ℂ) * X ^ 4 : ℂ[X]).natDegree := by
    rw [h1]; compute_degree!
  rw [show C (-27 : ℂ) * X ^ 4 + C (32 - 36 * α) * X ^ 3 +
        C (-4 * α ^ 3 + 4 * α ^ 2 + 144 * α - 24) * X ^ 2 +
        C (160 * α ^ 2 - 144 * α + 384) * X +
        C (16 * α ^ 4 - 16 * α ^ 3 - 128 * α ^ 2 + 576 * α - 176) =
      C (-27 : ℂ) * X ^ 4 +
        (C (32 - 36 * α) * X ^ 3 + C (-4 * α ^ 3 + 4 * α ^ 2 + 144 * α - 24) * X ^ 2 +
          C (160 * α ^ 2 - 144 * α + 384) * X +
          C (16 * α ^ 4 - 16 * α ^ 3 - 128 * α ^ 2 + 576 * α - 176)) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

/-- Helper expanding a `4 × 4` determinant whose top-right entry `(0, 3)` vanishes. -/
private lemma det_fin_four_topRight_zero (a₀ a₁ a₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ) :
    (!![a₀, a₁, a₂, 0; b₀, b₁, b₂, b₃; c₀, c₁, c₂, c₃; d₀, d₁, d₂, d₃] :
      Matrix (Fin 4) (Fin 4) ℂ).det =
      a₀ * (!![b₁, b₂, b₃; c₁, c₂, c₃; d₁, d₂, d₃] : Matrix (Fin 3) (Fin 3) ℂ).det -
        a₁ * (!![b₀, b₂, b₃; c₀, c₂, c₃; d₀, d₂, d₃] : Matrix (Fin 3) (Fin 3) ℂ).det +
        a₂ * (!![b₀, b₁, b₃; c₀, c₁, c₃; d₀, d₁, d₃] : Matrix (Fin 3) (Fin 3) ℂ).det := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    !![a₀, a₁, a₂, 0; b₀, b₁, b₂, b₃; c₀, c₁, c₂, c₃; d₀, d₁, d₂, d₃]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs0 : M.submatrix Fin.succ (Fin.succAbove 0) = !![b₁, b₂, b₃; c₁, c₂, c₃; d₁, d₂, d₃] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs1 : M.submatrix Fin.succ (Fin.succAbove 1) = !![b₀, b₂, b₃; c₀, c₂, c₃; d₀, d₂, d₃] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs2 : M.submatrix Fin.succ (Fin.succAbove 2) = !![b₀, b₁, b₃; c₀, c₁, c₃; d₀, d₁, d₃] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hs0, hs1, hs2]; simp [M, Fin.isValue]; ring

/-- Closed-form determinant of the sparse `5 × 5` Sylvester matrix of a quadratic `d` and a
cubic `c`. -/
private lemma det_sylvester_two_three (c₀ c₁ c₂ c₃ d₀ d₁ d₂ : ℂ) :
    (!![c₀, 0, d₀, 0, 0; c₁, c₀, d₁, d₀, 0; c₂, c₁, d₂, d₁, d₀;
        c₃, c₂, 0, d₂, d₁; 0, c₃, 0, 0, d₂] : Matrix (Fin 5) (Fin 5) ℂ).det =
      c₀ ^ 2 * d₂ ^ 3 - c₀ * c₁ * d₁ * d₂ ^ 2 + c₀ * c₂ * (d₁ ^ 2 * d₂ - 2 * d₀ * d₂ ^ 2) +
        c₀ * c₃ * (3 * d₀ * d₁ * d₂ - d₁ ^ 3) + c₁ ^ 2 * d₀ * d₂ ^ 2 -
        c₁ * c₂ * d₀ * d₁ * d₂ + c₁ * c₃ * (d₀ * d₁ ^ 2 - 2 * d₀ ^ 2 * d₂) +
        c₂ ^ 2 * d₀ ^ 2 * d₂ - c₂ * c₃ * d₀ ^ 2 * d₁ + c₃ ^ 2 * d₀ ^ 3 := by
  let M : Matrix (Fin 5) (Fin 5) ℂ :=
    !![c₀, 0, d₀, 0, 0; c₁, c₀, d₁, d₀, 0; c₂, c₁, d₂, d₁, d₀;
       c₃, c₂, 0, d₂, d₁; 0, c₃, 0, 0, d₂]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have h0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      !![c₀, d₁, d₀, 0; c₁, d₂, d₁, d₀; c₂, 0, d₂, d₁; c₃, 0, 0, d₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (Fin.succAbove 2) =
      !![c₁, c₀, d₀, 0; c₂, c₁, d₁, d₀; c₃, c₂, d₂, d₁; 0, c₃, 0, d₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h0, h2, det_fin_four_topRight_zero, det_fin_four_topRight_zero]
  simp [M, Matrix.det_fin_three, Fin.isValue]; ring

/-- Evaluating `selfCrossingFResPoly α` at `E` recovers
`Res_β(selfCrossingPoly α E, ∂_β selfCrossingPoly α E)`. -/
theorem selfCrossing_fRes_eval (α E : ℂ) :
    Polynomial.resultant (selfCrossingPoly α E) (selfCrossingPoly α E).derivative 4 3 =
      (selfCrossingFResPoly α).eval E := by
  let f : ℂ[X] := selfCrossingPoly α E
  let f' : ℂ[X] := f.derivative
  have hf'_eq : f' = C 4 * X ^ 3 + C 6 * X ^ 2 + C (2 * α) * X - C E := by
    simp only [f', f, selfCrossingPoly_def, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_one]
    simp only [map_mul, map_ofNat, map_natCast]; ring
  have hf'_deg : f'.natDegree ≤ 3 := by rw [hf'_eq]; compute_degree!
  let q : ℂ[X] := -(C (1 / 4 : ℂ) * X + C (1 / 8 : ℂ))
  have hq_deg : q.natDegree + 3 ≤ 4 := by
    have : q.natDegree ≤ 1 := by simp only [q]; compute_degree!
    omega
  let r : ℂ[X] := f + f' * q
  have hr_eq :
      r = C (α / 2 - 3 / 4) * X ^ 2 + C (-(3 * E / 4) - α / 4) * X + C (1 + E / 8) := by
    have hr1 :
        r = (C (1 : ℂ) - C 4 * C (1 / 4)) * X ^ 4 +
          (C 2 - C 4 * C (1 / 8) - C 6 * C (1 / 4)) * X ^ 3 +
          (C α - C 6 * C (1 / 8) - C (2 * α) * C (1 / 4)) * X ^ 2 +
          (-C E - C (2 * α) * C (1 / 8) + C E * C (1 / 4)) * X +
          (C 1 + C E * C (1 / 8)) := by
      simp only [r, f, q, selfCrossingPoly_def, hf'_eq, map_one]; ring
    rw [hr1]
    simp only [← map_mul, ← map_sub, ← map_add, ← map_neg]
    simp only [show (1 : ℂ) - 4 * (1 / 4) = 0 by ring,
      show (2 : ℂ) - 4 * (1 / 8) - 6 * (1 / 4) = 0 by ring,
      show α - 6 * (1 / 8) - 2 * α * (1 / 4) = α / 2 - 3 / 4 by ring,
      show -E - 2 * α * (1 / 8) + E * (1 / 4) = -(3 * E / 4) - α / 4 by ring,
      show 1 + E * (1 / 8) = 1 + E / 8 by ring, map_zero, zero_mul, zero_add]
  have hr_deg : r.natDegree ≤ 2 := by rw [hr_eq]; compute_degree!
  have hstep1 : Polynomial.resultant f f' 4 3 = Polynomial.resultant r f' 4 3 :=
    (Polynomial.resultant_add_mul_left f f' q 4 3 hq_deg hf'_deg).symm
  have hfc3 : f'.coeff 3 = 4 := by rw [hf'_eq]; simp [Polynomial.coeff_X_pow]
  have hstep2 : Polynomial.resultant r f' 4 3 = 16 * Polynomial.resultant r f' 2 3 := by
    have hadd := Polynomial.resultant_add_left_deg r f' 2 3 2 hr_deg
    rw [hfc3] at hadd
    calc
      Polynomial.resultant r f' 4 3 = (-1 : ℂ) ^ (3 * 2) * 4 ^ 2 * Polynomial.resultant r f' 2 3 :=
        hadd
      _ = 16 * Polynomial.resultant r f' 2 3 := by norm_num
  rw [hstep1, hstep2, Polynomial.resultant]
  have hrc0 : r.coeff 0 = 1 + E / 8 := by rw [hr_eq]; simp
  have hrc1 : r.coeff 1 = -(3 * E / 4) - α / 4 := by
    rw [hr_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hrc2 : r.coeff 2 = α / 2 - 3 / 4 := by
    rw [hr_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hfc0 : f'.coeff 0 = -E := by rw [hf'_eq]; simp
  have hfc1 : f'.coeff 1 = 2 * α := by rw [hf'_eq]; simp
  have hfc2 : f'.coeff 2 = 6 := by rw [hf'_eq]; simp [Polynomial.coeff_X_pow]
  have hmat :
      Polynomial.sylvester r f' 2 3 =
        !![f'.coeff 0, 0, r.coeff 0, 0, 0;
           f'.coeff 1, f'.coeff 0, r.coeff 1, r.coeff 0, 0;
           f'.coeff 2, f'.coeff 1, r.coeff 2, r.coeff 1, r.coeff 0;
           f'.coeff 3, f'.coeff 2, 0, r.coeff 2, r.coeff 1;
           0, f'.coeff 3, 0, 0, r.coeff 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Polynomial.sylvester, Fin.addCases, Set.mem_Icc]
  rw [hmat, det_sylvester_two_three, hrc0, hrc1, hrc2, hfc0, hfc1, hfc2, hfc3,
    selfCrossingFResPoly_def]
  simp; ring

/-- At `α = 3`, `selfCrossingFResPoly 3` factors with a double root at `E = -2`. -/
theorem selfCrossing_fRes_factor_at_three :
    selfCrossingFResPoly 3 = (X + 2) ^ 2 * (C (-27 : ℂ) * X ^ 2 + C 32 * X + C 316) := by
  rw [selfCrossingFResPoly_def]
  rw [show (32 - 36 * (3 : ℂ)) = -76 by norm_num,
    show (-4 * (3 : ℂ) ^ 3 + 4 * (3 : ℂ) ^ 2 + 144 * (3 : ℂ) - 24) = 336 by norm_num,
    show (160 * (3 : ℂ) ^ 2 - 144 * (3 : ℂ) + 384) = 1392 by norm_num,
    show (16 * (3 : ℂ) ^ 4 - 16 * (3 : ℂ) ^ 3 - 128 * (3 : ℂ) ^ 2 + 576 * (3 : ℂ) - 176) =
      1264 by norm_num]
  simp only [map_neg, map_ofNat]; ring

/-- `(X + 2) ^ 2` divides `selfCrossingFResPoly 3`. -/
theorem selfCrossing_fRes_dvd_at_three :
    (X + 2 : ℂ[X]) ^ 2 ∣ selfCrossingFResPoly 3 :=
  ⟨C (-27 : ℂ) * X ^ 2 + C 32 * X + C 316, selfCrossing_fRes_factor_at_three⟩

/-- At the self-crossing transition `α = 3`, the nested resultant vanishes with coincident endpoint
`E = -2`. -/
theorem selfCrossing_nested_resultant_zero :
    Polynomial.resultant (selfCrossingFResPoly 3) (selfCrossingFResPoly 3).derivative 4 3 = 0 ∧
      2 ≤ (selfCrossingFResPoly 3).rootMultiplicity (-2) := by
  have hdeg : (selfCrossingFResPoly 3).natDegree = 4 := selfCrossingFResPoly_natDegree 3
  have hne : selfCrossingFResPoly 3 ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hmult : 2 ≤ (selfCrossingFResPoly 3).rootMultiplicity (-2) := by
    rw [Polynomial.le_rootMultiplicity_iff hne]
    simpa only [map_neg, map_ofNat, sub_neg_eq_add] using selfCrossing_fRes_dvd_at_three
  refine ⟨?_, hmult⟩
  have hiff := transition_nested_resultant_eq_zero_iff (fRes := selfCrossingFResPoly 3) (by omega)
  rw [hdeg] at hiff
  exact hiff.mpr ⟨-2, hmult⟩

end Papers.arxiv_2311_14921

end
