module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01611.CongruentialGenerators
public import Papers.arxiv_2311_01611.PolygonalFrames

/-!
# Rational-Time Polygonal Curves and Closed-Form Observables

This module formalizes Sections 1 and 2 of Sandeep Kumar, *Pseudorandomness of the Schrödinger map
equation* (`arXiv:2311.01611v1`), under standard Lean axioms, combining the frame-chain geometry of
`Papers.«arxiv-2311.01611».PolygonalFrames` with the Gauss-sum phase engine of
`Papers.«arxiv-2311.01611».GaussPhase`:

1. **Rational-time evolved curves, vertices, and one-sided tangents**: `rationalTime`,
   `galileanCornerShift`, `activeEdgeStep`, `activeVertexPos`, `evolvedActiveAngle`,
   `minkowskiEvolvedTangent`, `minkowskiEvolvedCurve`, `euclidEvolvedTangent`, and
   `euclidEvolvedCurve` construct the globally continuous piecewise-linear polygonal curves at
   rational times $t_{p,q}$ together with hyperboloid and sphere tangent chains
   (`TauCeti.hyperboloid` and `Metric.sphere`) and exact one-sided vertex derivatives `derivWithin`.
2. **Closed-form observables across all four polygon families**: `planarMinkowskiZ`, `hhpZ`, `chpZ`,
   and `ehpZ` are defined directly from consecutive evolved tangent vectors (and proven equal to the
   corresponding `derivWithin` triple and scalar products on evolved polygonal curves), evaluated
   across all parity regimes of $q$, shown to depend solely on `modularPhi`, and unified in
   `main_theorem_polygonal_observables` and `main_theorem_polygonal_observables_conserved`.

## Main declarations

* `Papers.«arxiv-2311.01611».rationalTime`, `Papers.«arxiv-2311.01611».galileanCornerShift`,
  `Papers.«arxiv-2311.01611».activeEdgeStep`, `Papers.«arxiv-2311.01611».activeVertexPos`,
  `Papers.«arxiv-2311.01611».evolvedActiveAngle`
* `Papers.«arxiv-2311.01611».minkowskiEvolvedTangent`,
  `Papers.«arxiv-2311.01611».minkowskiEvolvedCurve`,
  `Papers.«arxiv-2311.01611».euclidEvolvedTangent`,
  `Papers.«arxiv-2311.01611».euclidEvolvedCurve`
* `Papers.«arxiv-2311.01611».planarMinkowskiX`, `Papers.«arxiv-2311.01611».planarMinkowskiY`,
  `Papers.«arxiv-2311.01611».planarMinkowskiZ`, `Papers.«arxiv-2311.01611».hhpX`,
  `Papers.«arxiv-2311.01611».hhpY`, `Papers.«arxiv-2311.01611».hhpZ`,
  `Papers.«arxiv-2311.01611».chpX`, `Papers.«arxiv-2311.01611».chpY`,
  `Papers.«arxiv-2311.01611».chpZ`, `Papers.«arxiv-2311.01611».ehpX`,
  `Papers.«arxiv-2311.01611».ehpY`, `Papers.«arxiv-2311.01611».ehpZ`
* `Papers.«arxiv-2311.01611».main_theorem_polygonal_observables`,
  `Papers.«arxiv-2311.01611».main_theorem_polygonal_observables_conserved`

## Source correspondence

* `PseduorandomSME.tex` (`arXiv:2311.01611v1`), Sections 1--2 (Theorem 1):
  rational-time polygonal curves, vertex shifts, parity-branch observable computations, and unified
  closed-form theorem.
-/

public section

namespace Papers.arxiv_2311_01611

open Complex
open scoped Real

/-! ### Section 1: Rational-Time Polygonal Curves, Vertex Locations, and One-Sided Tangents -/

/-- Rational evolution time $t_{p,q} = \frac{p}{q}\,\frac{r^2}{2\pi}$ associated to initial corner
period $r \in \mathbb{R}$, numerator $p \in \mathbb{Z}$, and denominator $q \in \mathbb{N}$. -/
noncomputable def rationalTime (r : ℝ) (p : ℤ) (q : ℕ) : ℝ :=
  ((p : ℝ) / (q : ℝ)) * (r ^ 2 / (2 * Real.pi))

/-- Defining formula for `rationalTime`. -/
theorem rationalTime_def (r : ℝ) (p : ℤ) (q : ℕ) :
    rationalTime r p q = ((p : ℝ) / (q : ℝ)) * (r ^ 2 / (2 * Real.pi)) := by rfl

/-- Galilean spatial corner shift $s_{p,q} = 2 \gamma t_{p,q}$ induced by torsion wave number
$\gamma$ at rational time $t_{p,q}$. -/
noncomputable def galileanCornerShift (r γ : ℝ) (p : ℤ) (q : ℕ) : ℝ :=
  2 * γ * rationalTime r p q

/-- Defining formula for `galileanCornerShift`. -/
theorem galileanCornerShift_def (r γ : ℝ) (p : ℤ) (q : ℕ) :
    galileanCornerShift r γ p q = 2 * γ * rationalTime r p q := by rfl

/-- For planar polygons ($\gamma = 0$), the Galilean spatial corner shift vanishes identically. -/
@[simp, grind =]
theorem galileanCornerShift_planar (l : ℝ) (p : ℤ) (q : ℕ) :
    galileanCornerShift l 0 p q = 0 := by simp [galileanCornerShift_def]

/-- For hyperbolic helical polygons ($r = l \ne 0$, $\gamma = \theta_0 / l$), the Galilean corner
shift equals $l \theta_0 p / (\pi q)$. -/
theorem galileanCornerShift_hhp {l : ℝ} (hl : l ≠ 0) (θ₀ : ℝ) (p : ℤ) (q : ℕ) :
    galileanCornerShift l (θ₀ / l) p q = l * θ₀ * (p : ℝ) / (Real.pi * (q : ℝ)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [galileanCornerShift_def, rationalTime_def]
  by_cases hq : q = 0
  · subst hq; simp
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq; field_simp

/-- For circular and Euclidean helical polygons ($r = 2\pi / M$, $\gamma = M \theta_0 / (2\pi)$
with $M > 0$), the Galilean corner shift equals $2 \theta_0 p / (M q)$. -/
theorem galileanCornerShift_ehp {M : ℕ} (hM : 0 < M) (θ₀ : ℝ) (p : ℤ) (q : ℕ) :
    galileanCornerShift (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) p q =
      2 * θ₀ * (p : ℝ) / ((M : ℝ) * (q : ℝ)) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [galileanCornerShift_def, rationalTime_def]
  by_cases hq : q = 0
  · subst hq; simp
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq; field_simp

private lemma gamma_mul_r_circular {M : ℕ} (hM : 0 < M) (θ₀ : ℝ) :
    ((M : ℝ) * θ₀ / (2 * Real.pi)) * (2 * Real.pi / (M : ℝ)) = θ₀ := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Uniform arc-length step $\Delta s$ between consecutive active corners at rational time
$t_{p,q}$: $r / q$ when $q$ is odd and $2 r / q$ when $q$ is even. -/
noncomputable def activeEdgeStep (r : ℝ) (q : ℕ) : ℝ :=
  if q % 2 = 1 then r / (q : ℝ) else 2 * r / (q : ℝ)

/-- Defining formula for `activeEdgeStep`. -/
theorem activeEdgeStep_def (r : ℝ) (q : ℕ) :
    activeEdgeStep r q = if q % 2 = 1 then r / (q : ℝ) else 2 * r / (q : ℝ) := by rfl

/-- Active edge step when $q$ is odd: `activeEdgeStep r q = r / q`. -/
theorem activeEdgeStep_of_odd {q : ℕ} (hq : Odd q) (r : ℝ) :
    activeEdgeStep r q = r / (q : ℝ) := ite_eq_left (Nat.odd_iff.mp hq)

/-- Active edge step when $q$ is even: `activeEdgeStep r q = 2 * r / q`. -/
theorem activeEdgeStep_of_even {q : ℕ} (hq : Even q) (r : ℝ) :
    activeEdgeStep r q = 2 * r / (q : ℝ) :=
  ite_eq_right (by obtain ⟨k, rfl⟩ := hq; omega)

/-- For $r > 0$ and $q > 0$, `activeEdgeStep r q` is strictly positive. -/
theorem activeEdgeStep_pos {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 0 < q) :
    0 < activeEdgeStep r q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [activeEdgeStep_def]; split_ifs <;> positivity

/-- Arc-length location $s_m = s_{p,q} + k_m r / q$ of the $m$-th active polygonal vertex at
rational time $t_{p,q}$. -/
noncomputable def activeVertexPos (r γ : ℝ) (p : ℤ) (q : ℕ) (m : ℤ) : ℝ :=
  galileanCornerShift r γ p q + (activeCornerIndex q m : ℝ) * r / (q : ℝ)

/-- Defining formula for `activeVertexPos`. -/
theorem activeVertexPos_def (r γ : ℝ) (p : ℤ) (q : ℕ) (m : ℤ) :
    activeVertexPos r γ p q m =
      galileanCornerShift r γ p q + (activeCornerIndex q m : ℝ) * r / (q : ℝ) := by rfl

/-- Uniform step recurrence for active vertex locations when $q > 0$: $s_{m+1} = s_m + \Delta s$. -/
theorem activeVertexPos_succ {q : ℕ} (hq : 0 < q) (r γ : ℝ) (p m : ℤ) :
    activeVertexPos r γ p q (m + 1) = activeVertexPos r γ p q m + activeEdgeStep r q := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [activeVertexPos_def, activeVertexPos_def, activeEdgeStep_def]
  by_cases h1 : q % 2 = 1
  · have hodd : Odd q := Nat.odd_iff.mpr h1
    rw [ite_eq_left h1, activeCornerIndex_of_odd hodd, activeCornerIndex_of_odd hodd]
    push_cast; field_simp; ring
  · rw [ite_eq_right h1]
    by_cases h2 : q % 4 = 2
    · rw [activeCornerIndex_of_mod_four_eq_two h2, activeCornerIndex_of_mod_four_eq_two h2]
      push_cast; field_simp; ring
    · have h0 : q % 4 = 0 := by omega
      rw [activeCornerIndex_of_mod_four_eq_zero h0, activeCornerIndex_of_mod_four_eq_zero h0]
      push_cast; field_simp; ring

/-- Affine lattice formula $s_m = s_0 + m \Delta s$ for active vertex locations when $q > 0$. -/
theorem activeVertexPos_eq_zero_add_mul {q : ℕ} (hq : 0 < q) (r γ : ℝ) (p m : ℤ) :
    activeVertexPos r γ p q m = activeVertexPos r γ p q 0 + (m : ℝ) * activeEdgeStep r q := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [activeVertexPos_succ hq, ih]; push_cast; ring
  | pred k ih =>
    have hstep := activeVertexPos_succ hq r γ p (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at hstep
    push_cast at hstep ⊢; linarith

/-- Explicit planar active vertex locations across the three parity regimes of $q$:
$l m / q$ for odd $q$, $l (2 m - 1) / q$ (and $l (2 m + 1) / q$) for $q \equiv 2 \pmod{4}$, and
$2 l m / q$ for $q \equiv 0 \pmod{4}$. -/
theorem activeVertexPos_planar_formulas (l : ℝ) (p : ℤ) (q : ℕ) (m : ℤ) :
    (Odd q → activeVertexPos l 0 p q m = l * (m : ℝ) / (q : ℝ)) ∧
      (q % 4 = 2 →
        activeVertexPos l 0 p q m = l * (2 * (m : ℝ) - 1) / (q : ℝ) ∧
          activeVertexPos l 0 p q (m + 1) = l * (2 * (m : ℝ) + 1) / (q : ℝ)) ∧
      (q % 4 = 0 → activeVertexPos l 0 p q m = 2 * l * (m : ℝ) / (q : ℝ)) := by
  refine ⟨fun hodd ↦ ?_, fun h2 ↦ ⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · rw [activeVertexPos_def, galileanCornerShift_planar, activeCornerIndex_of_odd hodd]; ring
  · rw [activeVertexPos_def, galileanCornerShift_planar, activeCornerIndex_of_mod_four_eq_two h2]
    push_cast; ring
  · rw [activeVertexPos_def, galileanCornerShift_planar, activeCornerIndex_of_mod_four_eq_two h2]
    push_cast; ring
  · rw [activeVertexPos_def, galileanCornerShift_planar, activeCornerIndex_of_mod_four_eq_zero h0]
    push_cast; ring

/-- Explicit hyperbolic helical polygon (HHP) active vertex locations across the three parity
regimes of $q$ for $l \ne 0$, with $s_{p,q} = l \theta_0 p / (\pi q)$. -/
theorem activeVertexPos_hhp_formulas {l : ℝ} (hl : l ≠ 0) (θ₀ : ℝ) (p : ℤ) (q : ℕ) (m : ℤ) :
    let spq := l * θ₀ * (p : ℝ) / (Real.pi * (q : ℝ))
    (Odd q → activeVertexPos l (θ₀ / l) p q m = l * (m : ℝ) / (q : ℝ) + spq) ∧
      (q % 4 = 2 →
        activeVertexPos l (θ₀ / l) p q m = l * (2 * (m : ℝ) - 1) / (q : ℝ) + spq ∧
          activeVertexPos l (θ₀ / l) p q (m + 1) = l * (2 * (m : ℝ) + 1) / (q : ℝ) + spq) ∧
      (q % 4 = 0 → activeVertexPos l (θ₀ / l) p q m = 2 * l * (m : ℝ) / (q : ℝ) + spq) := by
  intro spq; have hsh := galileanCornerShift_hhp hl θ₀ p q
  refine ⟨fun hodd ↦ ?_, fun h2 ↦ ⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_odd hodd]; dsimp only [spq]; ring
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_mod_four_eq_two h2]
    dsimp only [spq]; push_cast; ring
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_mod_four_eq_two h2]
    dsimp only [spq]; push_cast; ring
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_mod_four_eq_zero h0]
    dsimp only [spq]; push_cast; ring

/-- Explicit circular and Euclidean helical polygon (CHP/EHP) active vertex locations across the
three parity regimes of $q$ for $M > 0$, with $s_{p,q} = 2 \theta_0 p / (M q)$. -/
theorem activeVertexPos_ehp_formulas {M : ℕ} (hM : 0 < M) (θ₀ : ℝ) (p : ℤ) (q : ℕ) (m : ℤ) :
    let r := 2 * Real.pi / (M : ℝ)
    let γ := (M : ℝ) * θ₀ / (2 * Real.pi)
    let spq := 2 * θ₀ * (p : ℝ) / ((M : ℝ) * (q : ℝ))
    (Odd q → activeVertexPos r γ p q m = 2 * Real.pi * (m : ℝ) / ((M : ℝ) * (q : ℝ)) + spq) ∧
      (q % 4 = 2 →
        activeVertexPos r γ p q m =
            2 * Real.pi * (2 * (m : ℝ) - 1) / ((M : ℝ) * (q : ℝ)) + spq ∧
          activeVertexPos r γ p q (m + 1) =
            2 * Real.pi * (2 * (m : ℝ) + 1) / ((M : ℝ) * (q : ℝ)) + spq) ∧
      (q % 4 = 0 →
        activeVertexPos r γ p q m = 4 * Real.pi * (m : ℝ) / ((M : ℝ) * (q : ℝ)) + spq) := by
  intro r γ spq
  have hsh : galileanCornerShift r γ p q = spq := galileanCornerShift_ehp hM θ₀ p q
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine ⟨fun hodd ↦ ?_, fun h2 ↦ ⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_odd hodd]; dsimp only [r]
    by_cases hq : q = 0
    · subst hq; simp
    · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq; field_simp; ring
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_mod_four_eq_two h2]
    dsimp only [r]; push_cast
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_mod_four_eq_two h2]
    dsimp only [r]; push_cast
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
  · rw [activeVertexPos_def, hsh, activeCornerIndex_of_mod_four_eq_zero h0]
    dsimp only [r]; push_cast
    by_cases hq : q = 0
    · subst hq; simp
    · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq; field_simp; ring

/-- Evolved active corner angle $\zeta_{k_j} = \theta_{k_j} + \gamma r k_j / q$ constructed from
initial period $r$ and Galilean wave number $\gamma$ at rational time $t_{p,q}$. -/
noncomputable def evolvedActiveAngle (r γ : ℝ) (p : ℤ) (q : ℕ) (j : ℤ) : ℝ :=
  gaussCornerAngle p q (activeCornerIndex q j) + γ * r * (activeCornerIndex q j : ℝ) / (q : ℝ)

/-- Defining formula for `evolvedActiveAngle`. -/
theorem evolvedActiveAngle_def (r γ : ℝ) (p : ℤ) (q : ℕ) (j : ℤ) :
    evolvedActiveAngle r γ p q j =
      gaussCornerAngle p q (activeCornerIndex q j) +
        γ * r * (activeCornerIndex q j : ℝ) / (q : ℝ) := by rfl

/-- `evolvedActiveAngle r γ p q j` coincides with `helicalCornerAngle p q (γ * r)` evaluated at
`activeCornerIndex q j`. -/
theorem evolvedActiveAngle_eq_helicalCornerAngle (r γ : ℝ) (p : ℤ) (q : ℕ) (j : ℤ) :
    evolvedActiveAngle r γ p q j = helicalCornerAngle p q (γ * r) (activeCornerIndex q j) := by
  rw [evolvedActiveAngle_def, helicalCornerAngle_def]; ring

/-- Evolved 3D tangent vector sequence in Minkowski 3-space $\mathbb{R}^{2,1}$ obtained by
integrating the hyperbolic corner transition chain across `evolvedActiveAngle r γ p q`. -/
noncomputable def minkowskiEvolvedTangent (r γ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ)
    (q : ℕ) (j : ℤ) : Fin 3 → ℝ :=
  frameTangent (hypFrameChain ρ_q (evolvedActiveAngle r γ p q) F₀ j)

/-- Defining formula for `minkowskiEvolvedTangent`. -/
theorem minkowskiEvolvedTangent_def (r γ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ)
    (q : ℕ) (j : ℤ) :
    minkowskiEvolvedTangent r γ ρ_q F₀ p q j =
      frameTangent (hypFrameChain ρ_q (evolvedActiveAngle r γ p q) F₀ j) := by rfl

/-- Globally continuous arc-length polygonal curve in Minkowski 3-space at rational time $t_{p,q}$,
with index alignment `j + 1` so that edge $(s_m, s_{m+1})$ has tangent `T (m + 1)`. -/
noncomputable def minkowskiEvolvedCurve (X₀ : Fin 3 → ℝ) (r γ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) (q : ℕ) : ℝ → Fin 3 → ℝ :=
  polygonalCurve X₀ (activeVertexPos r γ p q 0) (activeEdgeStep r q)
    (fun j ↦ minkowskiEvolvedTangent r γ ρ_q F₀ p q (j + 1))

/-- Defining formula for `minkowskiEvolvedCurve`. -/
theorem minkowskiEvolvedCurve_def (X₀ : Fin 3 → ℝ) (r γ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) (q : ℕ) :
    minkowskiEvolvedCurve X₀ r γ ρ_q F₀ p q =
      polygonalCurve X₀ (activeVertexPos r γ p q 0) (activeEdgeStep r q)
        (fun j ↦ minkowskiEvolvedTangent r γ ρ_q F₀ p q (j + 1)) := by rfl

/-- Evolved 3D tangent vector sequence in Euclidean 3-space $\mathbb{R}^3$ obtained by integrating
the Euclidean corner transition chain across `evolvedActiveAngle r γ p q`. -/
noncomputable def euclidEvolvedTangent (r γ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ)
    (q : ℕ) (j : ℤ) : Fin 3 → ℝ :=
  frameTangent (euclidFrameChain ρ_q (evolvedActiveAngle r γ p q) F₀ j)

/-- Defining formula for `euclidEvolvedTangent`. -/
theorem euclidEvolvedTangent_def (r γ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ)
    (q : ℕ) (j : ℤ) :
    euclidEvolvedTangent r γ ρ_q F₀ p q j =
      frameTangent (euclidFrameChain ρ_q (evolvedActiveAngle r γ p q) F₀ j) := by rfl

/-- Globally continuous arc-length polygonal curve in Euclidean 3-space at rational time $t_{p,q}$,
with index alignment `j + 1` so that edge $(s_m, s_{m+1})$ has tangent `T (m + 1)`. -/
noncomputable def euclidEvolvedCurve (X₀ : Fin 3 → ℝ) (r γ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) (q : ℕ) : ℝ → Fin 3 → ℝ :=
  polygonalCurve X₀ (activeVertexPos r γ p q 0) (activeEdgeStep r q)
    (fun j ↦ euclidEvolvedTangent r γ ρ_q F₀ p q (j + 1))

/-- Defining formula for `euclidEvolvedCurve`. -/
theorem euclidEvolvedCurve_def (X₀ : Fin 3 → ℝ) (r γ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) (q : ℕ) :
    euclidEvolvedCurve X₀ r γ ρ_q F₀ p q =
      polygonalCurve X₀ (activeVertexPos r γ p q 0) (activeEdgeStep r q)
        (fun j ↦ euclidEvolvedTangent r γ ρ_q F₀ p q (j + 1)) := by rfl

/-- Every Minkowski evolved tangent vector lies on $\mathbb{H}^2$ when $F_0 \in \mathrm{SO}^+(1,2)$.
-/
theorem minkowskiEvolvedTangent_mem_hyperbolicSheet2 (r γ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (p : ℤ) (q : ℕ) (j : ℤ) :
    minkowskiEvolvedTangent r γ ρ_q F₀ p q j ∈ hyperbolicSheet2 := by
  rw [minkowskiEvolvedTangent_def]
  exact hypFrameChain_tangent_mem_hyperbolicSheet2 ρ_q (evolvedActiveAngle r γ p q) hF₀ j

/-- Under `toMinkowskiSplit`, every Minkowski evolved tangent vector lies on
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` when $F_0 \in \mathrm{SO}^+(1,2)$. -/
theorem minkowskiEvolvedTangent_toMinkowskiSplit_mem_hyperboloid (r γ ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) (p : ℤ) (q : ℕ) (j : ℤ) :
    toMinkowskiSplit (minkowskiEvolvedTangent r γ ρ_q F₀ p q j) ∈
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
  toMinkowskiSplit_mem_hyperboloid_iff.mpr
    (minkowskiEvolvedTangent_mem_hyperbolicSheet2 r γ ρ_q hF₀ p q j)

/-- Every Euclidean evolved tangent vector maps via `WithLp.toLp 2` into the canonical unit sphere
$\mathbb{S}^2 \subset \mathbb{R}^3$ when $F_0 \in \mathrm{SO}(3)$. -/
theorem euclidEvolvedTangent_toLp_mem_sphere (r γ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : ℤ) (q : ℕ) (j : ℤ) :
    WithLp.toLp 2 (euclidEvolvedTangent r γ ρ_q F₀ p q j) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [euclidEvolvedTangent_def]
  exact euclidFrameChain_tangent_toLp_mem_sphere ρ_q (evolvedActiveAngle r γ p q) hF₀ j

/-- Global continuity of `minkowskiEvolvedCurve` on $\mathbb{R}$ for $r > 0$ and $q > 0$. -/
theorem continuous_minkowskiEvolvedCurve (X₀ : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (γ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    Continuous (minkowskiEvolvedCurve X₀ r γ ρ_q F₀ p q) :=
  continuous_polygonalCurve X₀ _ (activeEdgeStep_pos hr hq) _

/-- Global continuity of `euclidEvolvedCurve` on $\mathbb{R}$ for $r > 0$ and $q > 0$. -/
theorem continuous_euclidEvolvedCurve (X₀ : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (γ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    Continuous (euclidEvolvedCurve X₀ r γ ρ_q F₀ p q) :=
  continuous_polygonalCurve X₀ _ (activeEdgeStep_pos hr hq) _

/-- Exact one-sided derivatives of `minkowskiEvolvedCurve` at consecutive active vertices $s_m$ and
$s_{m+1}$ for $r > 0$ and $q > 0$: $\mathbf{T}(s_m^-) = T_m$,
$\mathbf{T}(s_m^+) = \mathbf{T}(s_{m+1}^-) = T_{m+1}$, and $\mathbf{T}(s_{m+1}^+) = T_{m+2}$. -/
theorem derivWithin_minkowskiEvolvedCurve_vertices (X₀ : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r)
    (γ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) (m : ℤ) :
    let X := minkowskiEvolvedCurve X₀ r γ ρ_q F₀ p q
    let T := minkowskiEvolvedTangent r γ ρ_q F₀ p q
    let sm := activeVertexPos r γ p q m
    let sm1 := activeVertexPos r γ p q (m + 1)
    derivWithin X (Set.Iic sm) sm = T m ∧ derivWithin X (Set.Ici sm) sm = T (m + 1) ∧
      derivWithin X (Set.Iic sm1) sm1 = T (m + 1) ∧
      derivWithin X (Set.Ici sm1) sm1 = T (m + 2) := by
  intro X T sm sm1
  have hΔ := activeEdgeStep_pos hr hq
  have hsm := activeVertexPos_eq_zero_add_mul hq r γ p m
  have hsm1 := activeVertexPos_eq_zero_add_mul hq r γ p (m + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [sm, X]; rw [hsm, minkowskiEvolvedCurve_def, derivWithin_Iic_polygonalCurve _ _ hΔ]
    dsimp only [T]; rw [sub_add_cancel]
  · dsimp only [sm, X]; rw [hsm, minkowskiEvolvedCurve_def, derivWithin_Ici_polygonalCurve _ _ hΔ]
  · dsimp only [sm1, X]; rw [hsm1, minkowskiEvolvedCurve_def, derivWithin_Iic_polygonalCurve _ _ hΔ]
    dsimp only [T]; rw [sub_add_cancel]
  · dsimp only [sm1, X]; rw [hsm1, minkowskiEvolvedCurve_def, derivWithin_Ici_polygonalCurve _ _ hΔ]
    dsimp only [T]; rw [show m + 1 + 1 = m + 2 by ring]

/-- Exact one-sided derivatives of `euclidEvolvedCurve` at consecutive active vertices $s_m$ and
$s_{m+1}$ for $r > 0$ and $q > 0$: $\mathbf{T}(s_m^-) = T_m$,
$\mathbf{T}(s_m^+) = \mathbf{T}(s_{m+1}^-) = T_{m+1}$, and $\mathbf{T}(s_{m+1}^+) = T_{m+2}$. -/
theorem derivWithin_euclidEvolvedCurve_vertices (X₀ : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r)
    (γ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) (m : ℤ) :
    let X := euclidEvolvedCurve X₀ r γ ρ_q F₀ p q
    let T := euclidEvolvedTangent r γ ρ_q F₀ p q
    let sm := activeVertexPos r γ p q m
    let sm1 := activeVertexPos r γ p q (m + 1)
    derivWithin X (Set.Iic sm) sm = T m ∧ derivWithin X (Set.Ici sm) sm = T (m + 1) ∧
      derivWithin X (Set.Iic sm1) sm1 = T (m + 1) ∧
      derivWithin X (Set.Ici sm1) sm1 = T (m + 2) := by
  intro X T sm sm1
  have hΔ := activeEdgeStep_pos hr hq
  have hsm := activeVertexPos_eq_zero_add_mul hq r γ p m
  have hsm1 := activeVertexPos_eq_zero_add_mul hq r γ p (m + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [sm, X]; rw [hsm, euclidEvolvedCurve_def, derivWithin_Iic_polygonalCurve _ _ hΔ]
    dsimp only [T]; rw [sub_add_cancel]
  · dsimp only [sm, X]; rw [hsm, euclidEvolvedCurve_def, derivWithin_Ici_polygonalCurve _ _ hΔ]
  · dsimp only [sm1, X]; rw [hsm1, euclidEvolvedCurve_def, derivWithin_Iic_polygonalCurve _ _ hΔ]
    dsimp only [T]; rw [sub_add_cancel]
  · dsimp only [sm1, X]; rw [hsm1, euclidEvolvedCurve_def, derivWithin_Ici_polygonalCurve _ _ hΔ]
    dsimp only [T]; rw [show m + 1 + 1 = m + 2 by ring]

/-! ### Section 2: Four Polygon Families, Vertex-Derivative Identities, and Main Theorem -/

/-- Real part $x_{q,m}(p)$ for the planar $l$-polygon in Minkowski 3-space ($r = l$, $\gamma = 0$),
defined as the Minkowski triple product of three consecutive evolved tangent vectors. -/
noncomputable def planarMinkowskiX (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℝ :=
  let T := minkowskiEvolvedTangent l 0 ρ_q F₀ p q
  minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2))

/-- Imaginary part $y_{q,m}(p)$ for the planar $l$-polygon in Minkowski 3-space ($r = l$,
$\gamma = 0$), defined as the Minkowski scalar product $\mathbf{T}_m \circ_- \mathbf{T}_{m+2}$ in
signature $(+1, -1, -1)$. -/
noncomputable def planarMinkowskiY (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℝ :=
  let T := minkowskiEvolvedTangent l 0 ρ_q F₀ p q
  minkowskiDot (T m) (T (m + 2))

/-- Complex observable $z_{q,m}(p) = x_{q,m}(p) + i\,y_{q,m}(p)$ for the planar $l$-polygon in
Minkowski 3-space. -/
noncomputable def planarMinkowskiZ (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℂ :=
  (planarMinkowskiX l ρ_q F₀ q m p : ℂ) + Complex.I * (planarMinkowskiY l ρ_q F₀ q m p : ℂ)

/-- Defining formula for `planarMinkowskiX`. -/
theorem planarMinkowskiX_def (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    planarMinkowskiX l ρ_q F₀ q m p =
      let T := minkowskiEvolvedTangent l 0 ρ_q F₀ p q
      minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) := by rfl

/-- Defining formula for `planarMinkowskiY`. -/
theorem planarMinkowskiY_def (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    planarMinkowskiY l ρ_q F₀ q m p =
      let T := minkowskiEvolvedTangent l 0 ρ_q F₀ p q
      minkowskiDot (T m) (T (m + 2)) := by rfl

/-- Defining formula for `planarMinkowskiZ`. -/
theorem planarMinkowskiZ_def (l ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    planarMinkowskiZ l ρ_q F₀ q m p =
      (planarMinkowskiX l ρ_q F₀ q m p : ℂ) +
        Complex.I * (planarMinkowskiY l ρ_q F₀ q m p : ℂ) := by rfl

/-- Connection between `planarMinkowskiX`/`planarMinkowskiY` and one-sided `derivWithin` tangents
along the evolved piecewise-linear curve `minkowskiEvolvedCurve` at vertices $s_m, s_{m+1}$. -/
theorem planarMinkowski_eq_derivWithin (X₀ : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m p : ℤ) :
    let X := minkowskiEvolvedCurve X₀ l 0 ρ_q F₀ p q
    let sm := activeVertexPos l 0 p q m
    let sm1 := activeVertexPos l 0 p q (m + 1)
    planarMinkowskiX l ρ_q F₀ q m p =
        minkowskiTripleProduct (derivWithin X (Set.Iic sm) sm)
          (derivWithin X (Set.Ici sm) sm) (derivWithin X (Set.Ici sm1) sm1) ∧
      planarMinkowskiY l ρ_q F₀ q m p =
        minkowskiDot (derivWithin X (Set.Iic sm) sm) (derivWithin X (Set.Ici sm1) sm1) := by
  have hd := derivWithin_minkowskiEvolvedCurve_vertices X₀ hl 0 ρ_q F₀ p hq m
  rw [planarMinkowskiX_def, planarMinkowskiY_def]
  exact ⟨by rw [hd.1, hd.2.1, hd.2.2.2], by rw [hd.1, hd.2.2.2]⟩

/-- Real part $x_{q,m}(p)$ for the hyperbolic helical polygon (HHP) in Minkowski 3-space ($r = l$,
$\gamma = \theta_0 / l$). -/
noncomputable def hhpX (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) : ℝ :=
  let T := minkowskiEvolvedTangent l (θ₀ / l) ρ_q F₀ p q
  minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2))

/-- Imaginary part $y_{q,m}(p)$ for the hyperbolic helical polygon (HHP) in Minkowski 3-space
($r = l$, $\gamma = \theta_0 / l$). -/
noncomputable def hhpY (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) : ℝ :=
  let T := minkowskiEvolvedTangent l (θ₀ / l) ρ_q F₀ p q
  minkowskiDot (T m) (T (m + 2))

/-- Complex observable $z_{q,m}(p) = x_{q,m}(p) + i\,y_{q,m}(p)$ for the hyperbolic helical polygon
(HHP) in Minkowski 3-space. -/
noncomputable def hhpZ (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) : ℂ :=
  (hhpX l θ₀ ρ_q F₀ q m p : ℂ) + Complex.I * (hhpY l θ₀ ρ_q F₀ q m p : ℂ)

/-- Defining formula for `hhpX`. -/
theorem hhpX_def (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    hhpX l θ₀ ρ_q F₀ q m p =
      let T := minkowskiEvolvedTangent l (θ₀ / l) ρ_q F₀ p q
      minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) := by rfl

/-- Defining formula for `hhpY`. -/
theorem hhpY_def (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    hhpY l θ₀ ρ_q F₀ q m p =
      let T := minkowskiEvolvedTangent l (θ₀ / l) ρ_q F₀ p q
      minkowskiDot (T m) (T (m + 2)) := by rfl

/-- Defining formula for `hhpZ`. -/
theorem hhpZ_def (l θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    hhpZ l θ₀ ρ_q F₀ q m p =
      (hhpX l θ₀ ρ_q F₀ q m p : ℂ) + Complex.I * (hhpY l θ₀ ρ_q F₀ q m p : ℂ) := by rfl

/-- Connection between `hhpX`/`hhpY` and one-sided `derivWithin` tangents along
`minkowskiEvolvedCurve` at vertices $s_m, s_{m+1}$. -/
theorem hhp_eq_derivWithin (X₀ : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (θ₀ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m p : ℤ) :
    let X := minkowskiEvolvedCurve X₀ l (θ₀ / l) ρ_q F₀ p q
    let sm := activeVertexPos l (θ₀ / l) p q m
    let sm1 := activeVertexPos l (θ₀ / l) p q (m + 1)
    hhpX l θ₀ ρ_q F₀ q m p =
        minkowskiTripleProduct (derivWithin X (Set.Iic sm) sm)
          (derivWithin X (Set.Ici sm) sm) (derivWithin X (Set.Ici sm1) sm1) ∧
      hhpY l θ₀ ρ_q F₀ q m p =
        minkowskiDot (derivWithin X (Set.Iic sm) sm) (derivWithin X (Set.Ici sm1) sm1) := by
  have hd := derivWithin_minkowskiEvolvedCurve_vertices X₀ hl (θ₀ / l) ρ_q F₀ p hq m
  rw [hhpX_def, hhpY_def]
  exact ⟨by rw [hd.1, hd.2.1, hd.2.2.2], by rw [hd.1, hd.2.2.2]⟩

/-- Real part $x_{q,m}(p)$ for the circular helical polygon (CHP) in Minkowski 3-space
($r = 2\pi / M$, $\gamma = M \theta_0 / (2\pi)$). -/
noncomputable def chpX (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℝ :=
  let T := minkowskiEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
    F₀ p q
  minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2))

/-- Imaginary part $y_{q,m}(p)$ for the circular helical polygon (CHP) in Minkowski 3-space
($r = 2\pi / M$, $\gamma = M \theta_0 / (2\pi)$). -/
noncomputable def chpY (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℝ :=
  let T := minkowskiEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
    F₀ p q
  minkowskiDot (T m) (T (m + 2))

/-- Complex observable $z_{q,m}(p) = x_{q,m}(p) + i\,y_{q,m}(p)$ for the circular helical polygon
(CHP) in Minkowski 3-space. -/
noncomputable def chpZ (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℂ :=
  (chpX M θ₀ ρ_q F₀ q m p : ℂ) + Complex.I * (chpY M θ₀ ρ_q F₀ q m p : ℂ)

/-- Defining formula for `chpX`. -/
theorem chpX_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    chpX M θ₀ ρ_q F₀ q m p =
      let T := minkowskiEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
        F₀ p q
      minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) := by rfl

/-- Defining formula for `chpY`. -/
theorem chpY_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    chpY M θ₀ ρ_q F₀ q m p =
      let T := minkowskiEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
        F₀ p q
      minkowskiDot (T m) (T (m + 2)) := by rfl

/-- Defining formula for `chpZ`. -/
theorem chpZ_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    chpZ M θ₀ ρ_q F₀ q m p =
      (chpX M θ₀ ρ_q F₀ q m p : ℂ) + Complex.I * (chpY M θ₀ ρ_q F₀ q m p : ℂ) := by rfl

/-- Connection between `chpX`/`chpY` and one-sided `derivWithin` tangents along
`minkowskiEvolvedCurve` at vertices $s_m, s_{m+1}$. -/
theorem chp_eq_derivWithin (X₀ : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m p : ℤ) :
    let r := 2 * Real.pi / (M : ℝ)
    let γ := (M : ℝ) * θ₀ / (2 * Real.pi)
    let X := minkowskiEvolvedCurve X₀ r γ ρ_q F₀ p q
    let sm := activeVertexPos r γ p q m
    let sm1 := activeVertexPos r γ p q (m + 1)
    chpX M θ₀ ρ_q F₀ q m p =
        minkowskiTripleProduct (derivWithin X (Set.Iic sm) sm)
          (derivWithin X (Set.Ici sm) sm) (derivWithin X (Set.Ici sm1) sm1) ∧
      chpY M θ₀ ρ_q F₀ q m p =
        minkowskiDot (derivWithin X (Set.Iic sm) sm) (derivWithin X (Set.Ici sm1) sm1) := by
  have hr : 0 < 2 * Real.pi / (M : ℝ) := by positivity
  have hd := derivWithin_minkowskiEvolvedCurve_vertices X₀ hr ((M : ℝ) * θ₀ / (2 * Real.pi))
    ρ_q F₀ p hq m
  rw [chpX_def, chpY_def]
  exact ⟨by rw [hd.1, hd.2.1, hd.2.2.2], by rw [hd.1, hd.2.2.2]⟩

/-- Real part $x_{q,m}(p)$ for the Euclidean helical polygon (EHP) in Euclidean 3-space
($r = 2\pi / M$, $\gamma = M \theta_0 / (2\pi)$). -/
noncomputable def ehpX (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℝ :=
  let T := euclidEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q F₀ p q
  euclidTripleProduct (T m) (T (m + 1)) (T (m + 2))

/-- Imaginary part $y_{q,m}(p)$ for the Euclidean helical polygon (EHP) in Euclidean 3-space
($r = 2\pi / M$, $\gamma = M \theta_0 / (2\pi)$). -/
noncomputable def ehpY (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℝ :=
  let T := euclidEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q F₀ p q
  T m ⬝ᵥ T (m + 2)

/-- Complex observable $z_{q,m}(p) = x_{q,m}(p) + i\,y_{q,m}(p)$ for the Euclidean helical polygon
(EHP) in Euclidean 3-space. -/
noncomputable def ehpZ (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ)
    (m p : ℤ) : ℂ :=
  (ehpX M θ₀ ρ_q F₀ q m p : ℂ) + Complex.I * (ehpY M θ₀ ρ_q F₀ q m p : ℂ)

/-- Defining formula for `ehpX`. -/
theorem ehpX_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    ehpX M θ₀ ρ_q F₀ q m p =
      let T := euclidEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
        F₀ p q
      euclidTripleProduct (T m) (T (m + 1)) (T (m + 2)) := by rfl

/-- Defining formula for `ehpY`. -/
theorem ehpY_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    ehpY M θ₀ ρ_q F₀ q m p =
      let T := euclidEvolvedTangent (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) ρ_q
        F₀ p q
      T m ⬝ᵥ T (m + 2) := by rfl

/-- Defining formula for `ehpZ`. -/
theorem ehpZ_def (M : ℕ) (θ₀ ρ_q : ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    ehpZ M θ₀ ρ_q F₀ q m p =
      (ehpX M θ₀ ρ_q F₀ q m p : ℂ) + Complex.I * (ehpY M θ₀ ρ_q F₀ q m p : ℂ) := by rfl

/-- Connection between `ehpX`/`ehpY` and one-sided `derivWithin` tangents along
`euclidEvolvedCurve` at vertices $s_m, s_{m+1}$. -/
theorem ehp_eq_derivWithin (X₀ : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m p : ℤ) :
    let r := 2 * Real.pi / (M : ℝ)
    let γ := (M : ℝ) * θ₀ / (2 * Real.pi)
    let X := euclidEvolvedCurve X₀ r γ ρ_q F₀ p q
    let sm := activeVertexPos r γ p q m
    let sm1 := activeVertexPos r γ p q (m + 1)
    ehpX M θ₀ ρ_q F₀ q m p =
        euclidTripleProduct (derivWithin X (Set.Iic sm) sm)
          (derivWithin X (Set.Ici sm) sm) (derivWithin X (Set.Ici sm1) sm1) ∧
      ehpY M θ₀ ρ_q F₀ q m p =
        derivWithin X (Set.Iic sm) sm ⬝ᵥ derivWithin X (Set.Ici sm1) sm1 := by
  have hr : 0 < 2 * Real.pi / (M : ℝ) := by positivity
  have hd := derivWithin_euclidEvolvedCurve_vertices X₀ hr ((M : ℝ) * θ₀ / (2 * Real.pi))
    ρ_q F₀ p hq m
  rw [ehpX_def, ehpY_def]
  exact ⟨by rw [hd.1, hd.2.1, hd.2.2.2], by rw [hd.1, hd.2.2.2]⟩

private lemma minkowski_complex_polar (ρ θ : ℝ) :
    ((Real.sinh ρ ^ 2 * Real.sin θ : ℝ) : ℂ) +
        Complex.I * ((Real.cosh ρ ^ 2 + Real.sinh ρ ^ 2 * Real.cos θ : ℝ) : ℂ) =
      Complex.I * (Real.cosh ρ : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ : ℂ) ^ 2 * Complex.exp (-(Complex.I * (θ : ℂ))) := by
  have hneg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [ofReal_neg]; ring
  have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - Complex.I * Real.sin θ := by
    rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma euclid_complex_polar (ρ θ : ℝ) :
    ((Real.sin ρ ^ 2 * Real.sin θ : ℝ) : ℂ) +
        Complex.I * ((Real.cos ρ ^ 2 - Real.sin ρ ^ 2 * Real.cos θ : ℝ) : ℂ) =
      Complex.I * (Real.cos ρ : ℂ) ^ 2 -
        Complex.I * (Real.sin ρ : ℂ) ^ 2 * Complex.exp (Complex.I * (θ : ℂ)) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * Real.sin θ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]; ring
  rw [hexp]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma minkowskiEvolved_triple_eq {r γ θ₀ : ℝ} (hγr : γ * r = θ₀) (ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    let T := minkowskiEvolvedTangent r γ ρ_q F₀ p q
    minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) =
      Real.sinh ρ_q ^ 2 * Real.sin (polygonPhaseTheta q m θ₀ p) := by
  intro T
  have hfc := minkowskiTripleProduct_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  change minkowskiTripleProduct (T m) (T (m + 1)) (T (m + 2)) = _ at hfc
  rw [hfc, evolvedActiveAngle_eq_helicalCornerAngle, evolvedActiveAngle_eq_helicalCornerAngle, hγr,
    sin_helicalCornerAngle_diff hq hp m θ₀]

private lemma minkowskiEvolved_dot_eq {r γ θ₀ : ℝ} (hγr : γ * r = θ₀) (ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    let T := minkowskiEvolvedTangent r γ ρ_q F₀ p q
    minkowskiDot (T m) (T (m + 2)) =
      Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 * Real.cos (polygonPhaseTheta q m θ₀ p) := by
  intro T
  have hfc := minkowskiDot_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  change minkowskiDot (T m) (T (m + 2)) = _ at hfc
  rw [hfc, evolvedActiveAngle_eq_helicalCornerAngle, evolvedActiveAngle_eq_helicalCornerAngle, hγr,
    cos_helicalCornerAngle_diff hq hp m θ₀]

private lemma euclidEvolved_triple_eq {r γ θ₀ : ℝ} (hγr : γ * r = θ₀) (ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    let T := euclidEvolvedTangent r γ ρ_q F₀ p q
    euclidTripleProduct (T m) (T (m + 1)) (T (m + 2)) =
      Real.sin ρ_q ^ 2 * Real.sin (polygonPhaseTheta q m θ₀ p) := by
  intro T
  have hfc := euclidTripleProduct_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  change euclidTripleProduct (T m) (T (m + 1)) (T (m + 2)) = _ at hfc
  rw [hfc, evolvedActiveAngle_eq_helicalCornerAngle, evolvedActiveAngle_eq_helicalCornerAngle, hγr,
    sin_helicalCornerAngle_diff hq hp m θ₀]

private lemma euclidEvolved_dot_eq {r γ θ₀ : ℝ} (hγr : γ * r = θ₀) (ρ_q : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    let T := euclidEvolvedTangent r γ ρ_q F₀ p q
    T m ⬝ᵥ T (m + 2) =
      Real.cos ρ_q ^ 2 - Real.sin ρ_q ^ 2 * Real.cos (polygonPhaseTheta q m θ₀ p) := by
  intro T
  have hfc := euclidDot_frameChain ρ_q (evolvedActiveAngle r γ p q) hF₀ m
  change T m ⬝ᵥ T (m + 2) = _ at hfc
  rw [hfc, evolvedActiveAngle_eq_helicalCornerAngle, evolvedActiveAngle_eq_helicalCornerAngle, hγr,
    cos_helicalCornerAngle_diff hq hp m θ₀]

/-- Closed-form evaluation of `planarMinkowskiX` for any $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$,
and $\gcd(|p|, q) = 1$:
$x_{q,m}(p) = \sinh^2 \rho_q\,\sin(\vartheta_{q,m}(p))$. -/
theorem planarMinkowskiX_eq (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀)
    {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    planarMinkowskiX l ρ_q F₀ q m p = Real.sinh ρ_q ^ 2 * Real.sin (polygonPhasePlanar q m p) := by
  rw [planarMinkowskiX_def, polygonPhasePlanar_def]
  exact minkowskiEvolved_triple_eq (zero_mul l) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `planarMinkowskiY` for any $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$,
and $\gcd(|p|, q) = 1$:
$y_{q,m}(p) = \cosh^2 \rho_q + \sinh^2 \rho_q\,\cos(\vartheta_{q,m}(p))$. -/
theorem planarMinkowskiY_eq (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀)
    {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    planarMinkowskiY l ρ_q F₀ q m p =
      Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 * Real.cos (polygonPhasePlanar q m p) := by
  rw [planarMinkowskiY_def, polygonPhasePlanar_def]
  exact minkowskiEvolved_dot_eq (zero_mul l) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `planarMinkowskiZ` for any $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$,
and $\gcd(|p|, q) = 1$:
$z_{q,m}(p) = i\cosh^2 \rho_q + i\sinh^2 \rho_q\,\exp(-i\,\vartheta_{q,m}(p))$. -/
theorem planarMinkowskiZ_eq (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀)
    {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    planarMinkowskiZ l ρ_q F₀ q m p =
      Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (polygonPhasePlanar q m p : ℂ))) := by
  rw [planarMinkowskiZ_def, planarMinkowskiX_eq l ρ_q hF₀ hq m hp,
    planarMinkowskiY_eq l ρ_q hF₀ hq m hp]
  exact minkowski_complex_polar ρ_q (polygonPhasePlanar q m p)

/-- Explicit parity-branch formulas for planar Minkowski polygons when $q$ is odd,
$q \equiv 2 \pmod{4}$ (including the $\phi_1$ identity $\sin(32\pi \phi_1(p) m / q)$), and
$q \equiv 0 \pmod{4}$. -/
theorem planarMinkowski_parity_branches (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    (Odd q →
        planarMinkowskiX l ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 *
            Real.sin (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) / (q : ℝ)) ∧
        planarMinkowskiY l ρ_q F₀ q m p =
          Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 *
            Real.cos (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) / (q : ℝ))) ∧
      (q % 4 = 2 →
        planarMinkowskiX l ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 * Real.sin (32 * Real.pi * (modularPhi1 q p : ℝ) * (m : ℝ) / (q : ℝ)) ∧
        planarMinkowskiX l ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 *
            Real.sin (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) / ((q / 2 : ℕ) : ℝ)) ∧
        planarMinkowskiY l ρ_q F₀ q m p =
          Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 *
            Real.cos (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) / ((q / 2 : ℕ) : ℝ))) ∧
      (q % 4 = 0 →
        planarMinkowskiX l ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 *
            Real.sin (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) / (q : ℝ)) ∧
        planarMinkowskiY l ρ_q F₀ q m p =
          Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 *
            Real.cos (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) / (q : ℝ))) := by
  have hx := planarMinkowskiX_eq l ρ_q hF₀ hq m hp
  have hy := planarMinkowskiY_eq l ρ_q hF₀ hq m hp
  refine ⟨fun hodd ↦ ⟨?_, ?_⟩, fun h2 ↦ ⟨?_, ?_, ?_⟩, fun h0 ↦ ⟨?_, ?_⟩⟩
  · rw [hx, polygonPhasePlanar_def, polygonPhaseTheta_of_odd hodd, add_zero]
  · rw [hy, polygonPhasePlanar_def, polygonPhaseTheta_of_odd hodd, add_zero]
  · let α : ℝ := 32 * Real.pi * (modularPhi1 q p : ℝ) * (m : ℝ) / (q : ℝ)
    have hexp : Complex.exp ((polygonPhasePlanar q m p : ℂ) * Complex.I) =
        Complex.exp ((α : ℂ) * Complex.I) := by
      refine (genQuadGaussSum_mul_conj_div_of_mod_four_eq_two h2 hp m).symm.trans
        ((genQuadGaussSum_mul_conj_div_of_mod_four_eq_two_phi1 h2 hp m).trans ?_)
      dsimp only [α]; push_cast; rfl
    have hsin : Real.sin (polygonPhasePlanar q m p) = Real.sin α := by
      simpa only [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hexp
    rw [hx, hsin]
  · rw [hx, polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_two h2, add_zero]
  · rw [hy, polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_two h2, add_zero]
  · rw [hx, polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_zero h0, mul_zero, add_zero]
  · rw [hy, polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_zero h0, mul_zero, add_zero]

/-- Closed-form evaluation of `hhpX` for $l \ne 0$, $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$x_{q,m}(p) = \sinh^2 \rho_q\,\sin(\vartheta_{q,m}^\theta(p))$. -/
theorem hhpX_eq {l : ℝ} (hl : l ≠ 0) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    hhpX l θ₀ ρ_q F₀ q m p = Real.sinh ρ_q ^ 2 * Real.sin (polygonPhaseTheta q m θ₀ p) := by
  rw [hhpX_def]
  exact minkowskiEvolved_triple_eq (div_mul_cancel₀ θ₀ hl) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `hhpY` for $l \ne 0$, $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$y_{q,m}(p) = \cosh^2 \rho_q + \sinh^2 \rho_q\,\cos(\vartheta_{q,m}^\theta(p))$. -/
theorem hhpY_eq {l : ℝ} (hl : l ≠ 0) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    hhpY l θ₀ ρ_q F₀ q m p =
      Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 * Real.cos (polygonPhaseTheta q m θ₀ p) := by
  rw [hhpY_def]
  exact minkowskiEvolved_dot_eq (div_mul_cancel₀ θ₀ hl) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `hhpZ` for $l \ne 0$, $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$z_{q,m}(p) = i\cosh^2 \rho_q + i\sinh^2 \rho_q\,\exp(-i\,\vartheta_{q,m}^\theta(p))$. -/
theorem hhpZ_eq {l : ℝ} (hl : l ≠ 0) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    hhpZ l θ₀ ρ_q F₀ q m p =
      Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ))) := by
  rw [hhpZ_def, hhpX_eq hl θ₀ ρ_q hF₀ hq m hp, hhpY_eq hl θ₀ ρ_q hF₀ hq m hp]
  exact minkowski_complex_polar ρ_q (polygonPhaseTheta q m θ₀ p)

/-- Explicit parity-branch formulas for hyperbolic helical polygons (HHP) when $q$ is odd,
$q \equiv 2 \pmod{4}$, and $q \equiv 0 \pmod{4}$. -/
theorem hhp_parity_branches {l : ℝ} (hl : l ≠ 0) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    (Odd q →
        hhpX l θ₀ ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 *
            Real.sin ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ)) ∧
        hhpY l θ₀ ρ_q F₀ q m p =
          Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 *
            Real.cos ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ))) ∧
      (q % 4 = 2 →
        hhpX l θ₀ ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 *
            Real.sin ((2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ)) ∧
        hhpY l θ₀ ρ_q F₀ q m p =
          Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 *
            Real.cos ((2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ))) ∧
      (q % 4 = 0 →
        hhpX l θ₀ ρ_q F₀ q m p =
          Real.sinh ρ_q ^ 2 *
            Real.sin
              ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ)) ∧
        hhpY l θ₀ ρ_q F₀ q m p =
          Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 *
            Real.cos
              ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ))) := by
  have hx := hhpX_eq hl θ₀ ρ_q hF₀ hq m hp
  have hy := hhpY_eq hl θ₀ ρ_q hF₀ hq m hp
  refine ⟨fun hodd ↦ ⟨?_, ?_⟩, fun h2 ↦ ⟨?_, ?_⟩, fun h0 ↦ ⟨?_, ?_⟩⟩
  · rw [hx, polygonPhaseTheta_of_odd hodd]
  · rw [hy, polygonPhaseTheta_of_odd hodd]
  · rw [hx, polygonPhaseTheta_of_mod_four_eq_two h2]
  · rw [hy, polygonPhaseTheta_of_mod_four_eq_two h2]
  · rw [hx, polygonPhaseTheta_of_mod_four_eq_zero h0]
  · rw [hy, polygonPhaseTheta_of_mod_four_eq_zero h0]

/-- Closed-form evaluation of `chpX` for $M > 0$, $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$x_{q,m}(p) = \sinh^2 \rho_q\,\sin(\vartheta_{q,m}^\theta(p))$. -/
theorem chpX_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    chpX M θ₀ ρ_q F₀ q m p = Real.sinh ρ_q ^ 2 * Real.sin (polygonPhaseTheta q m θ₀ p) := by
  rw [chpX_def]
  exact minkowskiEvolved_triple_eq (gamma_mul_r_circular hM θ₀) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `chpY` for $M > 0$, $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$y_{q,m}(p) = \cosh^2 \rho_q + \sinh^2 \rho_q\,\cos(\vartheta_{q,m}^\theta(p))$. -/
theorem chpY_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    chpY M θ₀ ρ_q F₀ q m p =
      Real.cosh ρ_q ^ 2 + Real.sinh ρ_q ^ 2 * Real.cos (polygonPhaseTheta q m θ₀ p) := by
  rw [chpY_def]
  exact minkowskiEvolved_dot_eq (gamma_mul_r_circular hM θ₀) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `chpZ` for $M > 0$, $F_0 \in \mathrm{SO}^+(1,2)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$z_{q,m}(p) = i\cosh^2 \rho_q + i\sinh^2 \rho_q\,\exp(-i\,\vartheta_{q,m}^\theta(p))$. -/
theorem chpZ_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    chpZ M θ₀ ρ_q F₀ q m p =
      Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
        Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ))) := by
  rw [chpZ_def, chpX_eq hM θ₀ ρ_q hF₀ hq m hp, chpY_eq hM θ₀ ρ_q hF₀ hq m hp]
  exact minkowski_complex_polar ρ_q (polygonPhaseTheta q m θ₀ p)

/-- Equality of circular and hyperbolic helical polygon observables in Minkowski 3-space whenever
$l \ne 0$ and $M > 0$: `chpZ` and `hhpZ` coincide identically for any initial frames. -/
theorem chpZ_eq_hhpZ {l : ℝ} (hl : l ≠ 0) {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ)
    (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (q : ℕ) (m p : ℤ) :
    chpZ M θ₀ ρ_q F₀ q m p = hhpZ l θ₀ ρ_q F₀ q m p := by
  have heq : evolvedActiveAngle (2 * Real.pi / (M : ℝ)) ((M : ℝ) * θ₀ / (2 * Real.pi)) p q =
      evolvedActiveAngle l (θ₀ / l) p q := by
    ext j
    rw [evolvedActiveAngle_eq_helicalCornerAngle, evolvedActiveAngle_eq_helicalCornerAngle,
      gamma_mul_r_circular hM θ₀, div_mul_cancel₀ θ₀ hl]
  simp only [chpZ_def, hhpZ_def, chpX_def, hhpX_def, chpY_def, hhpY_def,
    minkowskiEvolvedTangent_def, heq]

/-- Closed-form evaluation of `ehpX` for $M > 0$, $F_0 \in \mathrm{SO}(3)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$x_{q,m}(p) = \sin^2 \rho_q\,\sin(\vartheta_{q,m}^\theta(p))$. -/
theorem ehpX_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ehpX M θ₀ ρ_q F₀ q m p = Real.sin ρ_q ^ 2 * Real.sin (polygonPhaseTheta q m θ₀ p) := by
  rw [ehpX_def]
  exact euclidEvolved_triple_eq (gamma_mul_r_circular hM θ₀) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `ehpY` for $M > 0$, $F_0 \in \mathrm{SO}(3)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$y_{q,m}(p) = \cos^2 \rho_q - \sin^2 \rho_q\,\cos(\vartheta_{q,m}^\theta(p))$. -/
theorem ehpY_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ehpY M θ₀ ρ_q F₀ q m p =
      Real.cos ρ_q ^ 2 - Real.sin ρ_q ^ 2 * Real.cos (polygonPhaseTheta q m θ₀ p) := by
  rw [ehpY_def]
  exact euclidEvolved_dot_eq (gamma_mul_r_circular hM θ₀) ρ_q hF₀ hq hp m

/-- Closed-form evaluation of `ehpZ` for $M > 0$, $F_0 \in \mathrm{SO}(3)$, $q > 0$, and
$\gcd(|p|, q) = 1$:
$z_{q,m}(p) = i\cos^2 \rho_q - i\sin^2 \rho_q\,\exp(i\,\vartheta_{q,m}^\theta(p))$. -/
theorem ehpZ_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ehpZ M θ₀ ρ_q F₀ q m p =
      Complex.I * (Real.cos ρ_q : ℂ) ^ 2 -
        Complex.I * (Real.sin ρ_q : ℂ) ^ 2 *
          Complex.exp (Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ)) := by
  rw [ehpZ_def, ehpX_eq hM θ₀ ρ_q hF₀ hq m hp, ehpY_eq hM θ₀ ρ_q hF₀ hq m hp]
  exact euclid_complex_polar ρ_q (polygonPhaseTheta q m θ₀ p)

/-- Explicit parity-branch formulas for Euclidean helical polygons (EHP) when $q$ is odd,
$q \equiv 2 \pmod{4}$, and $q \equiv 0 \pmod{4}$. -/
theorem ehp_parity_branches {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    (Odd q →
        ehpX M θ₀ ρ_q F₀ q m p =
          Real.sin ρ_q ^ 2 *
            Real.sin ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ)) ∧
        ehpY M θ₀ ρ_q F₀ q m p =
          Real.cos ρ_q ^ 2 - Real.sin ρ_q ^ 2 *
            Real.cos ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ))) ∧
      (q % 4 = 2 →
        ehpX M θ₀ ρ_q F₀ q m p =
          Real.sin ρ_q ^ 2 *
            Real.sin ((2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ)) ∧
        ehpY M θ₀ ρ_q F₀ q m p =
          Real.cos ρ_q ^ 2 - Real.sin ρ_q ^ 2 *
            Real.cos ((2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ))) ∧
      (q % 4 = 0 →
        ehpX M θ₀ ρ_q F₀ q m p =
          Real.sin ρ_q ^ 2 *
            Real.sin
              ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ)) ∧
        ehpY M θ₀ ρ_q F₀ q m p =
          Real.cos ρ_q ^ 2 - Real.sin ρ_q ^ 2 *
            Real.cos
              ((2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ))) := by
  have hx := ehpX_eq hM θ₀ ρ_q hF₀ hq m hp
  have hy := ehpY_eq hM θ₀ ρ_q hF₀ hq m hp
  refine ⟨fun hodd ↦ ⟨?_, ?_⟩, fun h2 ↦ ⟨?_, ?_⟩, fun h0 ↦ ⟨?_, ?_⟩⟩
  · rw [hx, polygonPhaseTheta_of_odd hodd]
  · rw [hy, polygonPhaseTheta_of_odd hodd]
  · rw [hx, polygonPhaseTheta_of_mod_four_eq_two h2]
  · rw [hy, polygonPhaseTheta_of_mod_four_eq_two h2]
  · rw [hx, polygonPhaseTheta_of_mod_four_eq_zero h0]
  · rw [hy, polygonPhaseTheta_of_mod_four_eq_zero h0]

private lemma polygonPhaseTheta_congr_modularPhi {q : ℕ} (m : ℤ) (θ₀ : ℝ) {p₁ p₂ : ℤ}
    (hφ : modularPhi q p₁ = modularPhi q p₂) :
    polygonPhaseTheta q m θ₀ p₁ = polygonPhaseTheta q m θ₀ p₂ := by
  rw [polygonPhaseTheta_def, polygonPhaseTheta_def, hφ]

/-- For coprime numerators $p_1, p_2$ with `modularPhi q p₁ = modularPhi q p₂`, the planar
Minkowski observables $x_{q,m}$, $y_{q,m}$, and $z_{q,m}$ coincide. -/
theorem planarMinkowski_eq_of_modularPhi_eq (l ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p₁ p₂ : ℤ}
    (hp₁ : Nat.Coprime p₁.natAbs q) (hp₂ : Nat.Coprime p₂.natAbs q)
    (hφ : modularPhi q p₁ = modularPhi q p₂) :
    planarMinkowskiX l ρ_q F₀ q m p₁ = planarMinkowskiX l ρ_q F₀ q m p₂ ∧
      planarMinkowskiY l ρ_q F₀ q m p₁ = planarMinkowskiY l ρ_q F₀ q m p₂ ∧
      planarMinkowskiZ l ρ_q F₀ q m p₁ = planarMinkowskiZ l ρ_q F₀ q m p₂ := by
  have hph : polygonPhasePlanar q m p₁ = polygonPhasePlanar q m p₂ := by
    rw [polygonPhasePlanar_def, polygonPhasePlanar_def]
    exact polygonPhaseTheta_congr_modularPhi m 0 hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [planarMinkowskiX_eq l ρ_q hF₀ hq m hp₁, planarMinkowskiX_eq l ρ_q hF₀ hq m hp₂, hph]
  · rw [planarMinkowskiY_eq l ρ_q hF₀ hq m hp₁, planarMinkowskiY_eq l ρ_q hF₀ hq m hp₂, hph]
  · rw [planarMinkowskiZ_eq l ρ_q hF₀ hq m hp₁, planarMinkowskiZ_eq l ρ_q hF₀ hq m hp₂, hph]

/-- For coprime numerators $p_1, p_2$ with `modularPhi q p₁ = modularPhi q p₂`, the hyperbolic
helical polygon (HHP) observables $x_{q,m}$, $y_{q,m}$, and $z_{q,m}$ coincide. -/
theorem hhp_eq_of_modularPhi_eq {l : ℝ} (hl : l ≠ 0) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p₁ p₂ : ℤ}
    (hp₁ : Nat.Coprime p₁.natAbs q) (hp₂ : Nat.Coprime p₂.natAbs q)
    (hφ : modularPhi q p₁ = modularPhi q p₂) :
    hhpX l θ₀ ρ_q F₀ q m p₁ = hhpX l θ₀ ρ_q F₀ q m p₂ ∧
      hhpY l θ₀ ρ_q F₀ q m p₁ = hhpY l θ₀ ρ_q F₀ q m p₂ ∧
      hhpZ l θ₀ ρ_q F₀ q m p₁ = hhpZ l θ₀ ρ_q F₀ q m p₂ := by
  have hph := polygonPhaseTheta_congr_modularPhi m θ₀ hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [hhpX_eq hl θ₀ ρ_q hF₀ hq m hp₁, hhpX_eq hl θ₀ ρ_q hF₀ hq m hp₂, hph]
  · rw [hhpY_eq hl θ₀ ρ_q hF₀ hq m hp₁, hhpY_eq hl θ₀ ρ_q hF₀ hq m hp₂, hph]
  · rw [hhpZ_eq hl θ₀ ρ_q hF₀ hq m hp₁, hhpZ_eq hl θ₀ ρ_q hF₀ hq m hp₂, hph]

/-- For coprime numerators $p_1, p_2$ with `modularPhi q p₁ = modularPhi q p₂`, the circular
helical polygon (CHP) observables $x_{q,m}$, $y_{q,m}$, and $z_{q,m}$ coincide. -/
theorem chp_eq_of_modularPhi_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) {q : ℕ} (hq : 0 < q) (m : ℤ) {p₁ p₂ : ℤ}
    (hp₁ : Nat.Coprime p₁.natAbs q) (hp₂ : Nat.Coprime p₂.natAbs q)
    (hφ : modularPhi q p₁ = modularPhi q p₂) :
    chpX M θ₀ ρ_q F₀ q m p₁ = chpX M θ₀ ρ_q F₀ q m p₂ ∧
      chpY M θ₀ ρ_q F₀ q m p₁ = chpY M θ₀ ρ_q F₀ q m p₂ ∧
      chpZ M θ₀ ρ_q F₀ q m p₁ = chpZ M θ₀ ρ_q F₀ q m p₂ := by
  have hph := polygonPhaseTheta_congr_modularPhi m θ₀ hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [chpX_eq hM θ₀ ρ_q hF₀ hq m hp₁, chpX_eq hM θ₀ ρ_q hF₀ hq m hp₂, hph]
  · rw [chpY_eq hM θ₀ ρ_q hF₀ hq m hp₁, chpY_eq hM θ₀ ρ_q hF₀ hq m hp₂, hph]
  · rw [chpZ_eq hM θ₀ ρ_q hF₀ hq m hp₁, chpZ_eq hM θ₀ ρ_q hF₀ hq m hp₂, hph]

/-- For coprime numerators $p_1, p_2$ with `modularPhi q p₁ = modularPhi q p₂`, the Euclidean
helical polygon (EHP) observables $x_{q,m}$, $y_{q,m}$, and $z_{q,m}$ coincide. -/
theorem ehp_eq_of_modularPhi_eq {M : ℕ} (hM : 0 < M) (θ₀ ρ_q : ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m : ℤ) {p₁ p₂ : ℤ}
    (hp₁ : Nat.Coprime p₁.natAbs q) (hp₂ : Nat.Coprime p₂.natAbs q)
    (hφ : modularPhi q p₁ = modularPhi q p₂) :
    ehpX M θ₀ ρ_q F₀ q m p₁ = ehpX M θ₀ ρ_q F₀ q m p₂ ∧
      ehpY M θ₀ ρ_q F₀ q m p₁ = ehpY M θ₀ ρ_q F₀ q m p₂ ∧
      ehpZ M θ₀ ρ_q F₀ q m p₁ = ehpZ M θ₀ ρ_q F₀ q m p₂ := by
  have hph := polygonPhaseTheta_congr_modularPhi m θ₀ hφ
  refine ⟨?_, ?_, ?_⟩
  · rw [ehpX_eq hM θ₀ ρ_q hF₀ hq m hp₁, ehpX_eq hM θ₀ ρ_q hF₀ hq m hp₂, hph]
  · rw [ehpY_eq hM θ₀ ρ_q hF₀ hq m hp₁, ehpY_eq hM θ₀ ρ_q hF₀ hq m hp₂, hph]
  · rw [ehpZ_eq hM θ₀ ρ_q hF₀ hq m hp₁, ehpZ_eq hM θ₀ ρ_q hF₀ hq m hp₂, hph]

/-- Unified closed-form theorem for all four polygonal Schrödinger map observable families
(planar Minkowski $l$-polygon, hyperbolic helical polygon, circular helical polygon, and Euclidean
helical polygon) across all positive denominators $q > 0$ and coprime numerators $\gcd(|p|, q) = 1$.
-/
theorem main_theorem_polygonal_observables {l : ℝ} (hl : l ≠ 0) {M : ℕ} (hM : 0 < M)
    (θ₀ ρ_q : ℝ) {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hL₀ : IsSO12 L₀)
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 0 < q) (m : ℤ) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    planarMinkowskiZ l ρ_q L₀ q m p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
          Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (polygonPhasePlanar q m p : ℂ))) ∧
      hhpZ l θ₀ ρ_q L₀ q m p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
          Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ))) ∧
      chpZ M θ₀ ρ_q L₀ q m p =
        Complex.I * (Real.cosh ρ_q : ℂ) ^ 2 +
          Complex.I * (Real.sinh ρ_q : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ))) ∧
      ehpZ M θ₀ ρ_q R₀ q m p =
        Complex.I * (Real.cos ρ_q : ℂ) ^ 2 -
          Complex.I * (Real.sin ρ_q : ℂ) ^ 2 *
            Complex.exp (Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ)) :=
  ⟨planarMinkowskiZ_eq l ρ_q hL₀ hq m hp,
    hhpZ_eq hl θ₀ ρ_q hL₀ hq m hp,
    chpZ_eq hM θ₀ ρ_q hL₀ hq m hp,
    ehpZ_eq hM θ₀ ρ_q hR₀ hq m hp⟩

/-- Specialization of `main_theorem_polygonal_observables` to the Banica--Vega conserved
hyperbolic rapidity `hypConservedRapidity ρ₀_hyp q` and conserved Euclidean angle
`euclidConservedAngle ρ₀_euc q`, together with non-vanishing radius coefficients when
$\rho_{0,\mathrm{hyp}} \ne 0$, $\rho_{0,\mathrm{euc}} \in (0, \pi)$, and $q \ge 2$. -/
theorem main_theorem_polygonal_observables_conserved {l : ℝ} (hl : l ≠ 0) {M : ℕ} (hM : 0 < M)
    (θ₀ : ℝ) {ρ₀_hyp ρ₀_euc : ℝ} (hρ_hyp : ρ₀_hyp ≠ 0)
    (hρ_euc : ρ₀_euc ∈ Set.Ioo 0 Real.pi) {L₀ R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hL₀ : IsSO12 L₀)
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {q : ℕ} (hq : 2 ≤ q) (m : ℤ) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    let ρh := hypConservedRapidity ρ₀_hyp q
    let ρe := euclidConservedAngle ρ₀_euc q
    Real.sinh ρh ≠ 0 ∧ Real.sin ρe ≠ 0 ∧
      planarMinkowskiZ l ρh L₀ q m p =
        Complex.I * (Real.cosh ρh : ℂ) ^ 2 +
          Complex.I * (Real.sinh ρh : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (polygonPhasePlanar q m p : ℂ))) ∧
      hhpZ l θ₀ ρh L₀ q m p =
        Complex.I * (Real.cosh ρh : ℂ) ^ 2 +
          Complex.I * (Real.sinh ρh : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ))) ∧
      chpZ M θ₀ ρh L₀ q m p =
        Complex.I * (Real.cosh ρh : ℂ) ^ 2 +
          Complex.I * (Real.sinh ρh : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ))) ∧
      ehpZ M θ₀ ρe R₀ q m p =
        Complex.I * (Real.cos ρe : ℂ) ^ 2 -
          Complex.I * (Real.sin ρe : ℂ) ^ 2 *
            Complex.exp (Complex.I * (polygonPhaseTheta q m θ₀ p : ℂ)) :=
  have hq0 : 0 < q := by omega
  ⟨sinh_hypConservedRapidity_ne_zero hρ_hyp hq,
    sin_euclidConservedAngle_ne_zero hρ_euc hq,
    planarMinkowskiZ_eq l (hypConservedRapidity ρ₀_hyp q) hL₀ hq0 m hp,
    hhpZ_eq hl θ₀ (hypConservedRapidity ρ₀_hyp q) hL₀ hq0 m hp,
    chpZ_eq hM θ₀ (hypConservedRapidity ρ₀_hyp q) hL₀ hq0 m hp,
    ehpZ_eq hM θ₀ (euclidConservedAngle ρ₀_euc q) hR₀ hq0 m hp⟩

end Papers.arxiv_2311_01611
