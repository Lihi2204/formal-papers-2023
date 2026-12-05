module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2307_14494.ComplexPlaneProd

/-!
# O(n) Generator-Based Complex Orthogonal QR Step

This module formalizes the $O(n)$ generator-based superdiagonal elimination sweep, including the
rounding-error correction when $\|p q^T\|$ is large, the reverse
generator rotation back to lower Hessenberg form, and exact similarity and
characteristic-polynomial invariance for lower Hessenberg matrices $C = A + p q^T$ with $A^T = A$
(class $\mathcal{F}$) from Sections 4.1–4.3 of Hanwen Zhang and Vladimir Rokhlin, *Finding roots of
complex analytic functions via generalized colleague matrices* (`arXiv:2307.14494`), in Lean with
standard axioms.

## Main declarations

* `Matrix.elimPlaneRotations`, `Matrix.elimOrthogonalMatrix`, `Matrix.elimDiag`,
  `Matrix.elimSubdiag`, `Matrix.elimVecP`, `Matrix.elimVecQTilde`, `Matrix.elimVecPCorrected`,
  `Matrix.IsNonIsotropicElimSweep`: superdiagonal elimination sweep on generators in exact
  arithmetic and with large-rank-one rounding correction.
* `Matrix.isLowerTriangular_elimOrthogonalMatrix_mul`, `Matrix.elimVecPCorrected_eq_elimVecP`:
  triangularization of $C = A + p q^T$ and exact-arithmetic invariance under rounding correction.
* `Matrix.rotBackSweep`, `Matrix.rotBackDiag`, `Matrix.rotBackSuperdiag`, `Matrix.rotBackVecQ`:
  reverse generator rotation back to lower Hessenberg form.
* `Matrix.qrStepDiag`, `Matrix.qrStepSuperdiag`, `Matrix.qrStepVecP`, `Matrix.qrStepVecQ`,
  `Matrix.symmFromGenerators_qrStep_eq`, `Matrix.qrStep_add_vecMulVec_eq`,
  `Matrix.charpoly_qrStep_eq`, `Matrix.exists_nonHermitian_complexQR_witness`: combined $O(n)$
  complex orthogonal QR step invariance and $3 \times 3$ non-Hermitian witness.

## Source correspondence

* Section 4.1 (`\label{sec:overview}`, `\label{eq:Udef}`–`\label{eq:toAbar}`, `main.tex:733-809`).
* Section 4.2 (`\label{sec:qr:super}`,
  `main.tex:811-956`, `1406-1541`).
* Section 4.3 (`\label{sec:qr:sub}`, `main.tex:967-1014`, `1546-1618`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Matrix

private lemma suffix_induction {m : ℕ} (P : ℕ → Prop) (hbase : P m)
    (hstep : ∀ k < m, P (k + 1) → P k) : ∀ s ≤ m, P s := by
  intro s hs
  obtain ⟨d, rfl⟩ : ∃ d, s = m - d := ⟨m - s, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    by_cases hd : d < m
    · exact hstep (m - (d + 1)) (by omega)
        ((show m - d = m - (d + 1) + 1 by omega) ▸ ih (by omega))
    · exact (show m - (d + 1) = m - d by omega) ▸ ih (by omega)

private def planeRotVec {n : ℕ} {s : ℕ} (hs : s < n - 1) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin n → ℂ) : Fin n → ℂ :=
  let k0 : Fin n := ⟨s, by omega⟩
  let k1 : Fin n := ⟨s + 1, by omega⟩
  let w := Q *ᵥ ![v k0, v k1]
  Function.update (Function.update v k0 (w 0)) k1 (w 1)

private lemma planeRotVec_eq_planeOrthogonal_mulVec {n : ℕ} {s : ℕ} (hs : s < n - 1)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin n → ℂ) :
    planeRotVec hs Q v = planeOrthogonal ⟨s, by omega⟩ (show s + 1 < n by omega) Q *ᵥ v := by
  let k0 : Fin n := ⟨s, by omega⟩
  let k1 : Fin n := ⟨s + 1, by omega⟩
  have hne : k0 ≠ k1 := Fin.ne_of_val_ne (show s ≠ s + 1 by omega)
  ext i
  by_cases hi1 : i = k1
  · subst hi1; rw [planeRotVec, Function.update_self, planeOrthogonal_mulVec_succ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · by_cases hi0 : i = k0
    · subst hi0
      rw [planeRotVec, Function.update_of_ne hne, Function.update_self, planeOrthogonal_mulVec_self]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [planeRotVec, Function.update_of_ne hi1, Function.update_of_ne hi0,
        planeOrthogonal_mulVec_of_ne k0 (show s + 1 < n by omega) Q v hi0 hi1]

private lemma mul_planeSuffixProd_transpose_eq_zero {n : ℕ}
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsLowerTriangular) {s : ℕ} (hs : s ≤ n - 1) {i j : Fin n}
    (hij : (i : ℕ) + 1 < (j : ℕ) ∨ ((i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ s)) :
    (L * (planeSuffixProd Q s)ᵀ) i j = 0 := by
  refine suffix_induction (m := n - 1)
    (fun t ↦ ∀ a b : Fin n, ((a : ℕ) + 1 < (b : ℕ) ∨ ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) ≤ t)) →
      (L * (planeSuffixProd Q t)ᵀ) a b = 0)
    (fun a b hab ↦ by
      rw [planeSuffixProd_of_ge Q le_rfl, Matrix.transpose_one, Matrix.mul_one]
      have hab_nat : (a : ℕ) < (b : ℕ) := by omega
      exact hL (Fin.lt_def.mpr hab_nat)) ?_ s hs i j hij
  intro k hk ih a b hab
  rw [planeSuffixProd_of_lt Q hk, Matrix.transpose_mul, ← Matrix.mul_assoc]
  let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨k + 1, by omega⟩
  by_cases hb0 : b = k0
  · have hbval : (b : ℕ) = k := congr_arg Fin.val hb0
    have hak : (a : ℕ) < k := by omega
    rw [hb0, mul_planeOrthogonal_transpose_apply_self,
      ih a k0 (Or.inr ⟨hak, show k ≤ k + 1 by omega⟩),
      ih a k1 (Or.inl (show (a : ℕ) + 1 < k + 1 by omega))]; ring
  · by_cases hb1 : b = k1
    · have hbval : (b : ℕ) = k + 1 := congr_arg Fin.val hb1
      have hak : (a : ℕ) < k := by omega
      rw [hb1, mul_planeOrthogonal_transpose_apply_succ,
        ih a k0 (Or.inr ⟨hak, show k ≤ k + 1 by omega⟩),
        ih a k1 (Or.inl (show (a : ℕ) + 1 < k + 1 by omega))]; ring
    · have hb_ne0 : (b : ℕ) ≠ k := fun hv ↦ hb0 (Fin.ext hv)
      rw [mul_planeOrthogonal_transpose_apply_of_ne k0 (show k + 1 < n by omega)
        (Q ⟨k, hk⟩) _ a hb0 hb1]
      exact ih a b (by omega)

/-! ### Superdiagonal elimination on generators -/

private abbrev ElimState (n : ℕ) :=
  (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ) × (Fin n → ℂ)

private noncomputable def elimStep {n : ℕ} (q : Fin n → ℂ) (k : Fin (n - 1))
    (st : ElimState n) : ElimState n :=
  let hs : (k : ℕ) < n - 1 := k.isLt
  let k0 : Fin n := ⟨k, by omega⟩
  let k1 : Fin n := ⟨(k : ℕ) + 1, by omega⟩
  let Qk := complexEliminator ![st.2.1 k + st.2.2.2.1 k0 * q k1, st.1 k1 + st.2.2.2.1 k1 * q k1]
  let γ1 : Fin (n - 1) → ℂ :=
    if _ : 1 ≤ (k : ℕ) then
      Function.update st.2.2.1 ⟨(k : ℕ) - 1, by omega⟩
        ((Qk *ᵥ ![st.2.2.1 ⟨(k : ℕ) - 1, by omega⟩,
          -st.2.2.2.2 k1 * st.2.2.2.1 ⟨(k : ℕ) - 1, by omega⟩]) 0)
    else st.2.2.1
  let dg := Qk *ᵥ ![st.1 k0, γ1 k]
  let d1 := Function.update st.1 k0 (dg 0)
  let bd := Qk *ᵥ ![st.2.1 k, d1 k1]
  (Function.update d1 k1 (bd 1), Function.update st.2.1 k (bd 0), Function.update γ1 k (dg 1),
    planeRotVec hs Qk st.2.2.2.1, planeRotVec hs Qk st.2.2.2.2)

private noncomputable def elimSweepStage {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (s : ℕ) : ElimState n :=
  if hs : s < n - 1 then elimStep q ⟨s, hs⟩ (elimSweepStage d β p q (s + 1))
  else (d, β, β, p, q)
termination_by (n - 1) - s

private lemma elimSweepStage_of_ge {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {s : ℕ} (hs : n - 1 ≤ s) : elimSweepStage d β p q s = (d, β, β, p, q) := by
  rw [elimSweepStage, dite_eq_right (by omega)]

private lemma elimSweepStage_of_lt {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {s : ℕ} (hs : s < n - 1) :
    elimSweepStage d β p q s = elimStep q ⟨s, hs⟩ (elimSweepStage d β p q (s + 1)) := by
  rw [elimSweepStage, dite_eq_left hs]

/-- Complete exact-arithmetic generator superdiagonal elimination sweep from `k = n - 2` down to
`0`, returning `(d, β, γ, p, qTil)`. -/
noncomputable def elimSweep {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) :=
  elimSweepStage d β p q 0

/-- Two-component pivot vector `![βCur k + pCur k0 * q k1, dCur k1 + pCur k1 * q k1]` eliminated at
plane step `k : Fin (n - 1)`. -/
noncomputable def elimPivotVec {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (k : Fin (n - 1)) : Fin 2 → ℂ :=
  let st := elimSweepStage d β p q ((k : ℕ) + 1)
  ![st.2.1 k + st.2.2.2.1 ⟨k, by omega⟩ * q ⟨(k : ℕ) + 1, by omega⟩,
    st.1 ⟨(k : ℕ) + 1, by omega⟩ + st.2.2.2.1 ⟨(k : ℕ) + 1, by omega⟩ * q ⟨(k : ℕ) + 1, by omega⟩]

/-- Family of $2 \times 2$ complex orthogonal eliminators $Q_k \in \mathrm{SO}_2(\mathbb{C})$. -/
noncomputable def elimPlaneRotations {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (k : Fin (n - 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  complexEliminator (elimPivotVec d β p q k)

theorem elimPlaneRotations_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (k : Fin (n - 1)) :
    elimPlaneRotations d β p q k = complexEliminator (elimPivotVec d β p q k) := by rfl

@[simp, grind =]
theorem elimPlaneRotations_apply {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (k : Fin (n - 1)) :
    elimPlaneRotations d β p q k = complexEliminator (elimPivotVec d β p q k) := by rfl

/-- Accumulated $n \times n$ complex orthogonal transformation $U = U_0 U_1 \cdots U_{n-2}$. -/
noncomputable def elimOrthogonalMatrix {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := planeProduct (elimPlaneRotations d β p q)

theorem elimOrthogonalMatrix_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) :
    elimOrthogonalMatrix d β p q = planeProduct (elimPlaneRotations d β p q) := by rfl

/-- Diagonal generator vector $\underline{d} \in \mathbb{C}^n$ from superdiagonal elimination. -/
noncomputable def elimDiag {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ := (elimSweep d β p q).1

theorem elimDiag_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimDiag d β p q = (elimSweep d β p q).1 := by rfl

/-- Subdiagonal generator vector $\underline{\gamma} \in \mathbb{C}^{n-1}$ from superdiagonal
elimination. -/
noncomputable def elimSubdiag {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin (n - 1) → ℂ := (elimSweep d β p q).2.2.1

theorem elimSubdiag_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimSubdiag d β p q = (elimSweep d β p q).2.2.1 := by rfl

/-- Transformed rank-one vector $\underline{p} \in \mathbb{C}^n$ from superdiagonal elimination. -/
noncomputable def elimVecP {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ := (elimSweep d β p q).2.2.2.1

theorem elimVecP_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimVecP d β p q = (elimSweep d β p q).2.2.2.1 := by rfl

/-- Auxiliary rotated copy $\tilde{q} \in \mathbb{C}^n$ from superdiagonal elimination. -/
noncomputable def elimVecQTilde {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ := (elimSweep d β p q).2.2.2.2

theorem elimVecQTilde_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimVecQTilde d β p q = (elimSweep d β p q).2.2.2.2 := by rfl

private noncomputable def elimStepCorrected {n : ℕ} (q : Fin n → ℂ) (k : Fin (n - 1))
    (st : ElimState n) : ElimState n :=
  let out := elimStep q k st
  let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨(k : ℕ) + 1, by omega⟩
  let p1 := out.2.2.2.1
  let pNext :=
    @ite _ (‖p1 k0 * q k1‖ ^ 2 + ‖p1 k1 * q k1‖ ^ 2 > ‖out.2.1 k‖ ^ 2 + ‖out.1 k1‖ ^ 2)
      (Classical.propDecidable _) (Function.update p1 k0 (-out.2.1 k / q k1)) p1
  (out.1, out.2.1, out.2.2.1, pNext, out.2.2.2.2)

private noncomputable def elimSweepCorrectedStage {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) (s : ℕ) : ElimState n :=
  if hs : s < n - 1 then elimStepCorrected q ⟨s, hs⟩ (elimSweepCorrectedStage d β p q (s + 1))
  else (d, β, β, p, q)
termination_by (n - 1) - s

/-- Complete rounding-corrected superdiagonal elimination sweep from `k = n - 2` down to `0`. -/
noncomputable def elimSweepCorrected {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) :
    (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) :=
  elimSweepCorrectedStage d β p q 0

/-- Transformed rank-one vector $\underline{p} \in \mathbb{C}^n$ from `elimSweepCorrected`. -/
noncomputable def elimVecPCorrected {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ := (elimSweepCorrected d β p q).2.2.2.1

theorem elimVecPCorrected_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimVecPCorrected d β p q = (elimSweepCorrected d β p q).2.2.2.1 := by rfl

/-- `elimOrthogonalMatrix d β p q` belongs to $\mathrm{SO}_n(\mathbb{C})$ unconditionally. -/
@[simp]
theorem elimOrthogonalMatrix_mem_specialOrthogonalGroup {n : ℕ} (d : Fin n → ℂ)
    (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimOrthogonalMatrix d β p q ∈ specialOrthogonalGroup (Fin n) ℂ :=
  planeProduct_mem_specialOrthogonalGroup fun _ ↦ complexEliminator_mem_specialOrthogonalGroup _

/-- `elimOrthogonalMatrix d β p q` belongs to $\mathrm{O}_n(\mathbb{C})$ unconditionally. -/
@[simp]
theorem elimOrthogonalMatrix_mem_orthogonalGroup {n : ℕ} (d : Fin n → ℂ)
    (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimOrthogonalMatrix d β p q ∈ orthogonalGroup (Fin n) ℂ :=
  (elimOrthogonalMatrix_mem_specialOrthogonalGroup d β p q).1

private lemma elimSweepStage_pq_β {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {s : ℕ} (hs : s ≤ n - 1) :
    let st := elimSweepStage d β p q s
    let V := planeSuffixProd (elimPlaneRotations d β p q) s
    (∀ r : Fin (n - 1), (r : ℕ) < s → st.2.1 r = β r) ∧
      st.2.2.2.1 = V *ᵥ p ∧ st.2.2.2.2 = V *ᵥ q := by
  let Q := elimPlaneRotations d β p q
  refine suffix_induction (m := n - 1)
    (fun t ↦ let st := elimSweepStage d β p q t; let V := planeSuffixProd Q t
      (∀ r : Fin (n - 1), (r : ℕ) < t → st.2.1 r = β r) ∧
        st.2.2.2.1 = V *ᵥ p ∧ st.2.2.2.2 = V *ᵥ q)
    ⟨fun _ _ ↦ by simp [elimSweepStage_of_ge d β p q le_rfl],
      by simp [elimSweepStage_of_ge d β p q le_rfl],
      by simp [elimSweepStage_of_ge d β p q le_rfl]⟩
    (fun k hk ⟨ih_β, ih_p, ih_q⟩ ↦ ?_) s hs
  rw [elimSweepStage_of_lt d β p q hk]; dsimp only [elimStep]
  have hQk : complexEliminator
      ![(elimSweepStage d β p q (k + 1)).2.1 ⟨k, hk⟩ +
          (elimSweepStage d β p q (k + 1)).2.2.2.1 ⟨k, by omega⟩ * q ⟨k + 1, by omega⟩,
        (elimSweepStage d β p q (k + 1)).1 ⟨k + 1, by omega⟩ +
          (elimSweepStage d β p q (k + 1)).2.2.2.1 ⟨k + 1, by omega⟩ * q ⟨k + 1, by omega⟩] =
      Q ⟨k, hk⟩ := rfl
  refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (show (r : ℕ) ≠ k by omega))]
    exact ih_β r (by omega)
  · rw [planeRotVec_eq_planeOrthogonal_mulVec, hQk, ih_p, planeSuffixProd_of_lt Q hk,
      Matrix.mulVec_mulVec]
  · rw [planeRotVec_eq_planeOrthogonal_mulVec, hQk, ih_q, planeSuffixProd_of_lt Q hk,
      Matrix.mulVec_mulVec]

private lemma elimSweepStage_d_γ {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) {s : ℕ} (hs : s ≤ n - 1) :
    let st := elimSweepStage d β p q s
    let B := planeSuffixProd (elimPlaneRotations d β p q) s * symmFromGenerators d β p q
    (∀ i : Fin n, st.1 i = B i i) ∧
      (∀ r : Fin (n - 1), st.2.2.1 r = B ⟨(r : ℕ) + 1, by omega⟩ ⟨r, by omega⟩) := by
  let Q := elimPlaneRotations d β p q
  refine suffix_induction (m := n - 1)
    (fun t ↦ let st := elimSweepStage d β p q t
      let B := planeSuffixProd Q t * symmFromGenerators d β p q
      (∀ i : Fin n, st.1 i = B i i) ∧
        (∀ r : Fin (n - 1), st.2.2.1 r = B ⟨(r : ℕ) + 1, by omega⟩ ⟨r, by omega⟩)) ?_ ?_ s hs
  · refine ⟨fun _ ↦ by simp [elimSweepStage_of_ge d β p q le_rfl], fun r ↦ ?_⟩
    simp only [elimSweepStage_of_ge d β p q le_rfl, planeSuffixProd_of_ge Q le_rfl, Matrix.one_mul]
    exact (symmFromGenerators_apply_subdiag d β p q
      (i := ⟨(r : ℕ) + 1, by omega⟩) (j := ⟨r, by omega⟩) rfl).symm
  · intro k hk ⟨ih_d, ih_γ⟩
    obtain ⟨ih_β, ih_p, ih_q⟩ := elimSweepStage_pq_β d β p q (s := k + 1) (by omega)
    rw [elimSweepStage_of_lt d β p q hk]
    let st := elimSweepStage d β p q (k + 1); let V1 := planeSuffixProd Q (k + 1)
    let B1 := V1 * symmFromGenerators d β p q; let kFin : Fin (n - 1) := ⟨k, hk⟩
    let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨k + 1, by omega⟩
    let Qk := Q kFin; let Uk := planeOrthogonal k0 (show k + 1 < n by omega) Qk
    let γ1 : Fin (n - 1) → ℂ :=
      if _ : 1 ≤ k then
        Function.update st.2.2.1 ⟨k - 1, by omega⟩
          ((Qk *ᵥ ![st.2.2.1 ⟨k - 1, by omega⟩, -st.2.2.2.2 k1 * st.2.2.2.1 ⟨k - 1, by omega⟩]) 0)
      else st.2.2.1
    have hV : planeSuffixProd Q k = Uk * V1 := planeSuffixProd_of_lt Q hk
    have hB1_k0_k1 : B1 k0 k1 = β kFin := by
      change (planeSuffixProd Q (k + 1) * symmFromGenerators d β p q) k0 k1 = β kFin
      rw [planeSuffixProd_mul_apply_of_lt Q (k + 1) _ (show k < k + 1 by omega) k1,
        symmFromGenerators_apply_superdiag d β p q (show k + 1 = k + 1 from rfl)]
    have hγ1_k : γ1 kFin = st.2.2.1 kFin := by
      dsimp only [γ1]; split_ifs with hk1
      · exact Function.update_of_ne (Fin.ne_of_val_ne (show k ≠ k - 1 by omega)) _ _
      · rfl
    have hd1_k1 : Function.update st.1 k0 ((Qk *ᵥ ![st.1 k0, γ1 kFin]) 0) k1 = st.1 k1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (show k + 1 ≠ k by omega)) _ _
    refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
    · change Function.update (Function.update st.1 k0 ((Qk *ᵥ ![st.1 k0, γ1 kFin]) 0))
          k1 ((Qk *ᵥ ![st.2.1 kFin,
            Function.update st.1 k0 ((Qk *ᵥ ![st.1 k0, γ1 kFin]) 0) k1]) 1) i =
        (planeSuffixProd Q k * symmFromGenerators d β p q) i i
      rw [hV, Matrix.mul_assoc]; change _ = (Uk * B1) i i
      by_cases hi1 : i = k1
      · subst hi1
        rw [Function.update_self, hd1_k1, ih_β kFin (show k < k + 1 by omega), ih_d k1,
          planeOrthogonal_mul_apply_succ, hB1_k0_k1]
        simp [B1, V1, k0, k1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [Function.update_of_ne hi1]
        by_cases hi0 : i = k0
        · subst hi0
          rw [Function.update_self, hγ1_k, ih_d k0, ih_γ kFin, planeOrthogonal_mul_apply_self]
          simp [B1, V1, k0, kFin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · rw [Function.update_of_ne hi0, ih_d i,
            planeOrthogonal_mul_apply_of_ne k0 (show k + 1 < n by omega) Qk B1 hi0 hi1]
    · change Function.update γ1 kFin ((Qk *ᵥ ![st.1 k0, γ1 kFin]) 1) r =
        (planeSuffixProd Q k * symmFromGenerators d β p q) ⟨(r : ℕ) + 1, by omega⟩ ⟨r, by omega⟩
      rw [hV, Matrix.mul_assoc]
      change Function.update γ1 kFin ((Qk *ᵥ ![st.1 k0, γ1 kFin]) 1) r =
        (Uk * B1) ⟨(r : ℕ) + 1, by omega⟩ ⟨r, by omega⟩
      by_cases hrk : r = kFin
      · subst hrk; rw [Function.update_self, hγ1_k, ih_d k0, ih_γ kFin]
        change (Qk *ᵥ ![B1 k0 k0, B1 k1 k0]) 1 = (Uk * B1) k1 k0
        rw [planeOrthogonal_mul_apply_succ]
        simp [k0, k1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [Function.update_of_ne hrk]
        by_cases hrkm1 : 1 ≤ k ∧ (r : ℕ) = k - 1
        · obtain ⟨hk1, hrval⟩ := hrkm1
          let rSub : Fin (n - 1) := ⟨k - 1, by omega⟩
          let rVec : Fin n := ⟨k - 1, by omega⟩
          have hr1_eq : (⟨(r : ℕ) + 1, by omega⟩ : Fin n) = k0 :=
            Fin.ext (show (r : ℕ) + 1 = k by omega)
          have hr0_eq : (⟨r, by omega⟩ : Fin n) = rVec := Fin.ext hrval
          rw [hr1_eq, hr0_eq, Fin.ext hrval (b := rSub), planeOrthogonal_mul_apply_self]
          dsimp only [γ1]; rw [dite_eq_left hk1]
          change Function.update st.2.2.1 rSub
              ((Qk *ᵥ ![st.2.2.1 rSub, -st.2.2.2.2 k1 * st.2.2.2.1 rVec]) 0) rSub =
            Qk 0 0 * B1 k0 rVec + Qk 0 1 * B1 k1 rVec
          rw [Function.update_self, ih_γ rSub, ih_p, ih_q]
          have hsub_idx : (⟨(rSub : ℕ) + 1, by have := rSub.isLt; omega⟩ : Fin n) = k0 :=
            Fin.ext (by dsimp [rSub, k0]; omega)
          have hss := subsubdiag_planeSuffixProd_mul_eq Q d β p q
            (s := k + 1) (by omega) (show k + 1 < n by omega)
          have hB1_ss : B1 k1 rVec = -(V1 *ᵥ q) k1 * (V1 *ᵥ p) rVec := by
            rw [← (Fin.ext (show (k + 1) - 2 = k - 1 by omega) :
              (⟨(k + 1) - 2, by omega⟩ : Fin n) = rVec)]; exact hss
          rw [hB1_ss]
          change (Qk *ᵥ ![B1 ⟨(rSub : ℕ) + 1, by have := rSub.isLt; omega⟩ rVec,
              -(V1 *ᵥ q) k1 * (V1 *ᵥ p) rVec]) 0 = _
          rw [hsub_idx]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · have hr_ne_k : (r : ℕ) ≠ k := fun hv ↦ hrk (Fin.ext hv)
          rw [planeOrthogonal_mul_apply_of_ne k0 (show k + 1 < n by omega) Qk B1
            (Fin.ne_of_val_ne (show (r : ℕ) + 1 ≠ k by omega))
            (Fin.ne_of_val_ne (show (r : ℕ) + 1 ≠ k + 1 by omega))]
          dsimp only [γ1]; split_ifs with hk1
          · rw [Function.update_of_ne (Fin.ne_of_val_ne (show (r : ℕ) ≠ k - 1 by omega))]
            exact ih_γ r
          · exact ih_γ r

/-- Unconditional exactness of `elimDiag`: `elimDiag d β p q i` equals entry $(i, i)$ of
`elimOrthogonalMatrix d β p q * symmFromGenerators d β p q`. -/
theorem elimDiag_eq {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (i : Fin n) :
    elimDiag d β p q i = (elimOrthogonalMatrix d β p q * symmFromGenerators d β p q) i i := by
  rw [elimOrthogonalMatrix_def, planeProduct_def]
  exact (elimSweepStage_d_γ d β p q (Nat.zero_le _)).1 i

/-- Unconditional exactness of `elimSubdiag`: `elimSubdiag d β p q k` equals entry $(k+1, k)$ of
`elimOrthogonalMatrix d β p q * symmFromGenerators d β p q`. -/
theorem elimSubdiag_eq {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
    (k : Fin (n - 1)) :
    elimSubdiag d β p q k =
      (elimOrthogonalMatrix d β p q * symmFromGenerators d β p q)
        ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩ := by
  rw [elimOrthogonalMatrix_def, planeProduct_def]
  exact (elimSweepStage_d_γ d β p q (Nat.zero_le _)).2 k

/-- Unconditional exactness of `elimVecP`:
`elimVecP d β p q = elimOrthogonalMatrix d β p q *ᵥ p`. -/
theorem elimVecP_eq {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimVecP d β p q = elimOrthogonalMatrix d β p q *ᵥ p := by
  rw [elimOrthogonalMatrix_def, planeProduct_def]
  exact (elimSweepStage_pq_β d β p q (Nat.zero_le _)).2.1

/-- Unconditional exactness of `elimVecQTilde`:
`elimVecQTilde d β p q = elimOrthogonalMatrix d β p q *ᵥ q`. -/
theorem elimVecQTilde_eq {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    elimVecQTilde d β p q = elimOrthogonalMatrix d β p q *ᵥ q := by
  rw [elimOrthogonalMatrix_def, planeProduct_def]
  exact (elimSweepStage_pq_β d β p q (Nat.zero_le _)).2.2

/-- Non-isotropy condition across the superdiagonal elimination sweep: at every plane step
`k : Fin (n - 1)`, `x = elimPivotVec d β p q k` satisfies `x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∨ x = 0`. -/
def IsNonIsotropicElimSweep {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Prop :=
  ∀ k : Fin (n - 1),
    (elimPivotVec d β p q k) 0 ^ 2 + (elimPivotVec d β p q k) 1 ^ 2 ≠ 0 ∨
      elimPivotVec d β p q k = 0

theorem isNonIsotropicElimSweep_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) :
    IsNonIsotropicElimSweep d β p q =
      ∀ k : Fin (n - 1),
        (elimPivotVec d β p q k) 0 ^ 2 + (elimPivotVec d β p q k) 1 ^ 2 ≠ 0 ∨
          elimPivotVec d β p q k = 0 := by rfl

@[simp, grind =]
theorem isNonIsotropicElimSweep_iff {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} :
    IsNonIsotropicElimSweep d β p q ↔
      ∀ k : Fin (n - 1),
        (elimPivotVec d β p q k) 0 ^ 2 + (elimPivotVec d β p q k) 1 ^ 2 ≠ 0 ∨
          elimPivotVec d β p q k = 0 := Iff.rfl

private lemma elimStep_superdiag_add_eq_zero {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) (k : Fin (n - 1)) :
    let out := elimStep q k (elimSweepStage d β p q ((k : ℕ) + 1))
    out.2.1 k + out.2.2.2.1 ⟨k, by omega⟩ * q ⟨(k : ℕ) + 1, by omega⟩ = 0 := by
  intro out
  let st := elimSweepStage d β p q ((k : ℕ) + 1)
  let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨(k : ℕ) + 1, by omega⟩
  let xk := elimPivotVec d β p q k; let Qk := complexEliminator xk
  have hne : k0 ≠ k1 := Fin.ne_of_val_ne (by have := k.isLt; dsimp [k0, k1]; omega)
  have hβ : out.2.1 k = (Qk *ᵥ ![st.2.1 k, st.1 k1]) 0 := by
    dsimp only [out, elimStep]; rw [Function.update_self, Function.update_of_ne hne.symm]
    dsimp only [Qk, xk, elimPivotVec, st, k0, k1]
  have hp : out.2.2.2.1 k0 = (Qk *ᵥ ![st.2.2.2.1 k0, st.2.2.2.1 k1]) 0 := by
    dsimp only [out, elimStep]; rw [planeRotVec, Function.update_of_ne hne, Function.update_self]
    dsimp only [Qk, xk, elimPivotVec, st, k0, k1]
  rw [hβ, hp]
  have hlin : (Qk *ᵥ ![st.2.1 k, st.1 k1]) 0 +
      (Qk *ᵥ ![st.2.2.2.1 k0, st.2.2.2.1 k1]) 0 * q k1 = (Qk *ᵥ xk) 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, xk, elimPivotVec, st, k0, k1]; ring
  rw [hlin, complexEliminator_mulVec_zero (h k)]

/-- Under `IsNonIsotropicElimSweep d β p q`, `elimOrthogonalMatrix * (A + vecMulVec p q)` is lower
triangular. -/
theorem isLowerTriangular_elimOrthogonalMatrix_mul {n : ℕ} {d : Fin n → ℂ}
    {β : Fin (n - 1) → ℂ} {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) :
    (elimOrthogonalMatrix d β p q *
      (symmFromGenerators d β p q + vecMulVec p q)).IsLowerTriangular := by
  let A : Matrix (Fin n) (Fin n) ℂ := symmFromGenerators d β p q
  let C : Matrix (Fin n) (Fin n) ℂ := A + vecMulVec p q; let Q := elimPlaneRotations d β p q
  suffices haux : ∀ s ≤ n - 1, ∀ i j : Fin n,
      ((i : ℕ) + 1 < (j : ℕ) ∨ ((i : ℕ) < (j : ℕ) ∧ s ≤ (i : ℕ))) →
        (planeSuffixProd Q s * C) i j = 0 by
    intro i j hij; change i < j at hij
    rw [elimOrthogonalMatrix_def, planeProduct_def]
    exact haux 0 (Nat.zero_le _) i j (Or.inr ⟨Fin.lt_def.mp hij, Nat.zero_le _⟩)
  refine suffix_induction (m := n - 1)
    (fun t ↦ ∀ i j : Fin n, ((i : ℕ) + 1 < (j : ℕ) ∨ ((i : ℕ) < (j : ℕ) ∧ t ≤ (i : ℕ))) →
      (planeSuffixProd Q t * C) i j = 0)
    (fun i j hij ↦ by
      rw [planeSuffixProd_of_ge Q le_rfl, Matrix.one_mul]
      exact symmFromGenerators_add_vecMulVec_apply_gt d β p q (by omega)) ?_
  intro k hk ih i j hij
  rw [planeSuffixProd_of_lt Q hk, Matrix.mul_assoc]
  let kFin : Fin (n - 1) := ⟨k, hk⟩; let k0 : Fin n := ⟨k, by omega⟩
  let k1 : Fin n := ⟨k + 1, by omega⟩; let Qk := Q kFin
  let M : Matrix (Fin n) (Fin n) ℂ := planeSuffixProd Q (k + 1) * C
  by_cases hi0 : i = k0
  · have hival : (i : ℕ) = k := congr_arg Fin.val hi0; rw [hi0]
    by_cases hj1 : j = k1
    · rw [hj1, planeOrthogonal_mul_apply_self]
      obtain ⟨inv_β, inv_p, _⟩ := elimSweepStage_pq_β d β p q (s := k + 1) (by omega)
      obtain ⟨inv_d, _⟩ := elimSweepStage_d_γ d β p q (s := k + 1) (by omega)
      have hM_decomp : M = planeSuffixProd Q (k + 1) * A +
          vecMulVec (planeSuffixProd Q (k + 1) *ᵥ p) q := by
        change planeSuffixProd Q (k + 1) * (A + vecMulVec p q) = _
        rw [Matrix.mul_add, Matrix.mul_vecMulVec]
      have hM01 : M k0 k1 = (elimPivotVec d β p q kFin) 0 := by
        rw [hM_decomp, Matrix.add_apply, Matrix.vecMulVec_apply,
          planeSuffixProd_mul_apply_of_lt Q (k + 1) A (show k < k + 1 by omega) k1]
        change symmFromGenerators d β p q k0 k1 + (planeSuffixProd Q (k + 1) *ᵥ p) k0 * q k1 = _
        rw [symmFromGenerators_apply_superdiag d β p q (i := k0) (j := k1) rfl]
        simp [Q, elimPivotVec, kFin, k0, k1, inv_β kFin (show k < k + 1 by omega), inv_p]
      have hM11 : M k1 k1 = (elimPivotVec d β p q kFin) 1 := by
        rw [hM_decomp, Matrix.add_apply, Matrix.vecMulVec_apply]
        simp [Q, A, elimPivotVec, kFin, k1, inv_d k1, inv_p]
      change Qk 0 0 * M k0 k1 + Qk 0 1 * M k1 k1 = 0; rw [hM01, hM11]
      simpa [Qk, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        complexEliminator_mulVec_zero (h kFin)
    · have hj_ne : (j : ℕ) ≠ k + 1 := fun hval ↦ hj1 (Fin.ext hval)
      rw [planeOrthogonal_mul_apply_self, ih k0 j (Or.inl (show k + 1 < (j : ℕ) by omega)),
        ih k1 j (Or.inr ⟨show k + 1 < (j : ℕ) by omega, show k + 1 ≤ k + 1 by omega⟩)]; ring
  · by_cases hi1 : i = k1
    · have hival : (i : ℕ) = k + 1 := congr_arg Fin.val hi1
      rw [hi1, planeOrthogonal_mul_apply_succ, ih k0 j (Or.inl (show k + 1 < (j : ℕ) by omega)),
        ih k1 j (Or.inr ⟨show k + 1 < (j : ℕ) by omega, show k + 1 ≤ k + 1 by omega⟩)]; ring
    · rw [planeOrthogonal_mul_apply_of_ne k0 (show k + 1 < n by omega) Qk M hi0 hi1]
      have hik : (i : ℕ) ≠ k := fun hval ↦ hi0 (Fin.ext hval); exact ih i j (by omega)

/-- Whenever `‖p0 * q1‖ ^ 2 + ‖p1 * q1‖ ^ 2 > ‖b‖ ^ 2 + ‖d1‖ ^ 2`, the divisor `q1` is nonzero. -/
theorem ne_zero_of_correction_lt {p0 p1 q1 b d1 : ℂ}
    (hcorr : ‖p0 * q1‖ ^ 2 + ‖p1 * q1‖ ^ 2 > ‖b‖ ^ 2 + ‖d1‖ ^ 2) : q1 ≠ 0 := by
  intro hq
  simp only [hq, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hcorr
  linarith [show 0 ≤ ‖b‖ ^ 2 + ‖d1‖ ^ 2 by positivity]

/-- Under `IsNonIsotropicElimSweep d β p q`, `elimSweepCorrected = elimSweep`. -/
theorem elimSweepCorrected_eq_elimSweep {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) :
    elimSweepCorrected d β p q = elimSweep d β p q := by
  suffices hstage : ∀ s ≤ n - 1,
      elimSweepCorrectedStage d β p q s = elimSweepStage d β p q s from hstage 0 (Nat.zero_le _)
  refine suffix_induction (m := n - 1)
    (fun t ↦ elimSweepCorrectedStage d β p q t = elimSweepStage d β p q t)
    (by rw [elimSweepCorrectedStage, elimSweepStage, dite_eq_right (by omega),
          dite_eq_right (by omega)]) ?_
  intro k hk ih
  rw [elimSweepCorrectedStage, dite_eq_left hk, ih, elimSweepStage_of_lt d β p q hk]
  dsimp only [elimStepCorrected]
  let kFin : Fin (n - 1) := ⟨k, hk⟩; let out := elimStep q kFin (elimSweepStage d β p q (k + 1))
  let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨k + 1, by omega⟩
  have hzero : out.2.1 kFin + out.2.2.2.1 k0 * q k1 = 0 := elimStep_superdiag_add_eq_zero h kFin
  have hp_eq :
      @ite _ (‖out.2.2.2.1 k0 * q k1‖ ^ 2 + ‖out.2.2.2.1 k1 * q k1‖ ^ 2 >
          ‖out.2.1 kFin‖ ^ 2 + ‖out.1 k1‖ ^ 2) (Classical.propDecidable _)
        (Function.update out.2.2.2.1 k0 (-out.2.1 kFin / q k1)) out.2.2.2.1 = out.2.2.2.1 := by
    classical split_ifs with hcorr
    · have hq_ne : q k1 ≠ 0 := ne_zero_of_correction_lt hcorr
      have hneg : -out.2.1 kFin = out.2.2.2.1 k0 * q k1 := by linear_combination -hzero
      rw [hneg, mul_div_cancel_right₀ _ hq_ne, Function.update_eq_self]
    · rfl
  dsimp only [out, kFin, k0, k1] at hp_eq ⊢; rw [hp_eq]

/-- Under `IsNonIsotropicElimSweep d β p q`, `elimVecPCorrected = elimVecP`. -/
theorem elimVecPCorrected_eq_elimVecP {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) :
    elimVecPCorrected d β p q = elimVecP d β p q := by
  rw [elimVecPCorrected_def, elimVecP_def, elimSweepCorrected_eq_elimSweep h]

/-! ### Generator rotation back to lower Hessenberg form -/

private def rotBackStep {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (γB : Fin (n - 1) → ℂ) (pBar : Fin n → ℂ) {s : ℕ} (hs : s < n - 1)
    (st : (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ)) :
    (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ) :=
  let k : Fin (n - 1) := ⟨s, hs⟩; let k0 : Fin n := ⟨s, by omega⟩
  let k1 : Fin n := ⟨s + 1, by omega⟩; let Qk := Q k
  let db := Qk *ᵥ ![st.1 k0, -pBar k0 * st.2.2 k1]; let d1 := Function.update st.1 k0 (db 0)
  (Function.update d1 k1 ((Qk *ᵥ ![γB k, d1 k1]) 1), Function.update st.2.1 k (db 1),
    planeRotVec hs Qk st.2.2)

private def rotBackSweepStage {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Fin n → ℂ) (γB : Fin (n - 1) → ℂ) (pBar q : Fin n → ℂ) (s : ℕ) :
    (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ) :=
  if hs : s < n - 1 then rotBackStep Q γB pBar hs (rotBackSweepStage Q dB γB pBar q (s + 1))
  else (dB, 0, q)
termination_by (n - 1) - s

private def rotBackVecQStage {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin n → ℂ) (s : ℕ) : Fin n → ℂ :=
  if hs : s < n - 1 then planeRotVec hs (Q ⟨s, hs⟩) (rotBackVecQStage Q q (s + 1)) else q
termination_by (n - 1) - s

/-- Complete downward generator sweep rotating $B + \underline{p} q^T$ back to lower Hessenberg
form $B U^T + \underline{p} (U q)^T$. -/
def rotBackSweep {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Fin n → ℂ) (γB : Fin (n - 1) → ℂ) (pBar q : Fin n → ℂ) :
    (Fin n → ℂ) × (Fin (n - 1) → ℂ) × (Fin n → ℂ) := rotBackSweepStage Q dB γB pBar q 0

/-- Diagonal generator $\underline{d} \in \mathbb{C}^n$ produced by rotating $B$ by $U^T$. -/
def rotBackDiag {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Fin n → ℂ) (γB : Fin (n - 1) → ℂ) (pBar q : Fin n → ℂ) : Fin n → ℂ :=
  (rotBackSweep Q dB γB pBar q).1

theorem rotBackDiag_def {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Fin n → ℂ) (γB : Fin (n - 1) → ℂ) (pBar q : Fin n → ℂ) :
    rotBackDiag Q dB γB pBar q = (rotBackSweep Q dB γB pBar q).1 := by rfl

/-- Superdiagonal generator $\underline{\beta} \in \mathbb{C}^{n-1}$ from rotating $B$ by $U^T$. -/
def rotBackSuperdiag {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Fin n → ℂ) (γB : Fin (n - 1) → ℂ) (pBar q : Fin n → ℂ) : Fin (n - 1) → ℂ :=
  (rotBackSweep Q dB γB pBar q).2.1

theorem rotBackSuperdiag_def {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Fin n → ℂ) (γB : Fin (n - 1) → ℂ) (pBar q : Fin n → ℂ) :
    rotBackSuperdiag Q dB γB pBar q = (rotBackSweep Q dB γB pBar q).2.1 := by rfl

/-- Rotated rank-one vector $\underline{q} \in \mathbb{C}^n$ produced by $Q_{n-2}, \ldots, Q_0$. -/
def rotBackVecQ {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (q : Fin n → ℂ) :
    Fin n → ℂ := rotBackVecQStage Q q 0

/-- Exactness of `rotBackVecQ`: `rotBackVecQ Q q = planeProduct Q *ᵥ q`. -/
theorem rotBackVecQ_eq {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (q : Fin n → ℂ) :
    rotBackVecQ Q q = planeProduct Q *ᵥ q := by
  rw [planeProduct_def]
  suffices h : ∀ s ≤ n - 1, rotBackVecQStage Q q s = planeSuffixProd Q s *ᵥ q from
    h 0 (Nat.zero_le _)
  refine suffix_induction (m := n - 1)
    (fun t ↦ rotBackVecQStage Q q t = planeSuffixProd Q t *ᵥ q)
    (by rw [rotBackVecQStage, dite_eq_right (by omega), planeSuffixProd_of_ge Q le_rfl,
          Matrix.one_mulVec])
    (fun k hk ih ↦ by
      rw [rotBackVecQStage, dite_eq_left hk, ih, planeRotVec_eq_planeOrthogonal_mulVec,
        planeSuffixProd_of_lt Q hk, Matrix.mulVec_mulVec])

private lemma rotBackSweepStage_invariants {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ} {dB : Fin n → ℂ} {γB : Fin (n - 1) → ℂ} {pBar q : Fin n → ℂ}
    (hL : (B + vecMulVec pBar q).IsLowerTriangular) (hdB : dB = fun i ↦ B i i)
    (hγB : γB = fun k : Fin (n - 1) ↦ B ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩)
    {s : ℕ} (hs : s ≤ n - 1) :
    let st := rotBackSweepStage Q dB γB pBar q s; let V := planeSuffixProd Q s; let As := B * Vᵀ
    (∀ i : Fin n, st.1 i = As i i) ∧
      (∀ r : Fin (n - 1), s ≤ (r : ℕ) → st.2.1 r = As ⟨r, by omega⟩ ⟨(r : ℕ) + 1, by omega⟩) ∧
      st.2.2 = V *ᵥ q := by
  refine suffix_induction (m := n - 1)
    (fun t ↦ let st := rotBackSweepStage Q dB γB pBar q t; let V := planeSuffixProd Q t
      let As := B * Vᵀ; (∀ i : Fin n, st.1 i = As i i) ∧
        (∀ r : Fin (n - 1), t ≤ (r : ℕ) → st.2.1 r = As ⟨r, by omega⟩ ⟨(r : ℕ) + 1, by omega⟩) ∧
        st.2.2 = V *ᵥ q)
    (by rw [rotBackSweepStage, dite_eq_right (by omega), planeSuffixProd_of_ge Q le_rfl]
        exact ⟨fun _ ↦ by simp [hdB], fun r hr ↦ absurd r.isLt (by omega), by simp⟩) ?_ s hs
  intro k hk ⟨ih_d, ih_β, ih_q⟩
  rw [rotBackSweepStage, dite_eq_left hk]
  let st := rotBackSweepStage Q dB γB pBar q (k + 1); let V1 := planeSuffixProd Q (k + 1)
  let A1 : Matrix (Fin n) (Fin n) ℂ := B * V1ᵀ; let kFin : Fin (n - 1) := ⟨k, hk⟩
  let k0 : Fin n := ⟨k, by omega⟩; let k1 : Fin n := ⟨k + 1, by omega⟩
  let Qk := Q kFin; let Uk := planeOrthogonal k0 (show k + 1 < n by omega) Qk
  have hAs : B * (planeSuffixProd Q k)ᵀ = A1 * Ukᵀ := by
    rw [planeSuffixProd_of_lt Q hk, Matrix.transpose_mul, ← Matrix.mul_assoc]
  have hA1_k0_k1 : A1 k0 k1 = -pBar k0 * st.2.2 k1 := by
    have hz := mul_planeSuffixProd_transpose_eq_zero Q hL (s := k + 1) (by omega)
      (i := k0) (j := k1) (Or.inr ⟨show k < k + 1 by omega, show k + 1 ≤ k + 1 by omega⟩)
    have hexp : ((B + vecMulVec pBar q) * V1ᵀ) k0 k1 = A1 k0 k1 + pBar k0 * (V1 *ᵥ q) k1 := by
      rw [Matrix.add_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.add_apply,
        Matrix.vecMulVec_apply]
    rw [hexp, ← ih_q] at hz; linear_combination hz
  have hA1_k1_k0 : A1 k1 k0 = γB kFin := by
    change (B * (planeSuffixProd Q (k + 1))ᵀ) k1 k0 = γB kFin
    rw [mul_planeSuffixProd_transpose_apply_of_lt Q (k + 1) B k1 (show k < k + 1 by omega), hγB]
  have hd1_k1 : Function.update st.1 k0 ((Qk *ᵥ ![st.1 k0, -pBar k0 * st.2.2 k1]) 0) k1 = st.1 k1 :=
    Function.update_of_ne (Fin.ne_of_val_ne (show k + 1 ≠ k by omega)) _ _
  refine ⟨fun i ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · dsimp only [rotBackStep]; rw [hAs]
    by_cases hi1 : i = k1
    · subst hi1; rw [Function.update_self, hd1_k1, ih_d k1, ← hA1_k1_k0,
        mul_planeOrthogonal_transpose_apply_succ]
      simp [Qk, A1, V1, kFin, k0, k1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Function.update_of_ne hi1]
      by_cases hi0 : i = k0
      · subst hi0; rw [Function.update_self, ih_d k0, ← hA1_k0_k1,
          mul_planeOrthogonal_transpose_apply_self]
        simp [Qk, A1, V1, kFin, k0, k1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [Function.update_of_ne hi0, ih_d i,
          mul_planeOrthogonal_transpose_apply_of_ne k0 (show k + 1 < n by omega) Qk A1 i hi0 hi1]
  · dsimp only [rotBackStep]; rw [hAs]
    by_cases hrk : r = kFin
    · subst hrk; rw [Function.update_self, ih_d k0, ← hA1_k0_k1]
      change (Qk *ᵥ ![A1 k0 k0, A1 k0 k1]) 1 = (A1 * Ukᵀ) k0 k1
      rw [mul_planeOrthogonal_transpose_apply_succ]
      simp [k0, k1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Function.update_of_ne hrk]
      have hne_val : (r : ℕ) ≠ k := fun hv ↦ hrk (Fin.ext hv)
      rw [mul_planeOrthogonal_transpose_apply_of_ne k0 (show k + 1 < n by omega) Qk A1 _
        (Fin.ne_of_val_ne (show (r : ℕ) + 1 ≠ k by omega))
        (Fin.ne_of_val_ne (show (r : ℕ) + 1 ≠ k + 1 by omega))]
      exact ih_β r (by omega)
  · dsimp only [rotBackStep]
    rw [planeRotVec_eq_planeOrthogonal_mulVec, ih_q, planeSuffixProd_of_lt Q hk,
      Matrix.mulVec_mulVec]

/-- Exactness of `rotBackDiag`: whenever `B + vecMulVec pBar q` is lower triangular and `dB`, `γB`
are the diagonal and subdiagonal of `B`,
`rotBackDiag Q dB γB pBar q i = (B * (planeProduct Q)ᵀ) i i`. -/
theorem rotBackDiag_eq {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ} {dB : Fin n → ℂ} {γB : Fin (n - 1) → ℂ} {pBar q : Fin n → ℂ}
    (hL : (B + vecMulVec pBar q).IsLowerTriangular) (hdB : dB = fun i ↦ B i i)
    (hγB : γB = fun k : Fin (n - 1) ↦ B ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩) (i : Fin n) :
    rotBackDiag Q dB γB pBar q i = (B * (planeProduct Q)ᵀ) i i := by
  rw [planeProduct_def]
  exact (rotBackSweepStage_invariants Q hL hdB hγB (Nat.zero_le _)).1 i

/-- Exactness of `rotBackSuperdiag`: whenever `B + vecMulVec pBar q` is lower triangular and `dB`,
`γB` are the diagonal and subdiagonal of `B`, `rotBackSuperdiag Q dB γB pBar q k` equals entry
$(k, k+1)$ of `B * (planeProduct Q)ᵀ`. -/
theorem rotBackSuperdiag_eq {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ} {dB : Fin n → ℂ} {γB : Fin (n - 1) → ℂ} {pBar q : Fin n → ℂ}
    (hL : (B + vecMulVec pBar q).IsLowerTriangular) (hdB : dB = fun i ↦ B i i)
    (hγB : γB = fun k : Fin (n - 1) ↦ B ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩)
    (k : Fin (n - 1)) :
    rotBackSuperdiag Q dB γB pBar q k =
      (B * (planeProduct Q)ᵀ) ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ := by
  rw [planeProduct_def]
  exact (rotBackSweepStage_invariants Q hL hdB hγB (Nat.zero_le _)).2.1 k (Nat.zero_le _)

/-! ### Combined $O(n)$ complex orthogonal QR step -/

/-- Updated diagonal generator $d' \in \mathbb{C}^n$ from one unshifted $O(n)$ QR step. -/
noncomputable def qrStepDiag {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ :=
  rotBackDiag (elimPlaneRotations d β p q) (elimDiag d β p q) (elimSubdiag d β p q)
    (elimVecP d β p q) q

theorem qrStepDiag_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    qrStepDiag d β p q =
      rotBackDiag (elimPlaneRotations d β p q) (elimDiag d β p q) (elimSubdiag d β p q)
        (elimVecP d β p q) q := by rfl

/-- Updated superdiagonal generator $\beta' \in \mathbb{C}^{n-1}$ from one unshifted QR step. -/
noncomputable def qrStepSuperdiag {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin (n - 1) → ℂ :=
  rotBackSuperdiag (elimPlaneRotations d β p q) (elimDiag d β p q) (elimSubdiag d β p q)
    (elimVecP d β p q) q

theorem qrStepSuperdiag_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    qrStepSuperdiag d β p q =
      rotBackSuperdiag (elimPlaneRotations d β p q) (elimDiag d β p q) (elimSubdiag d β p q)
        (elimVecP d β p q) q := by rfl

/-- Updated rank-one vector $p' \in \mathbb{C}^n$ from one unshifted $O(n)$ QR step. -/
noncomputable def qrStepVecP {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ := elimVecP d β p q

theorem qrStepVecP_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    qrStepVecP d β p q = elimVecP d β p q := by rfl

/-- Updated rank-one vector $q' \in \mathbb{C}^n$ from one unshifted $O(n)$ QR step. -/
noncomputable def qrStepVecQ {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
    (p q : Fin n → ℂ) : Fin n → ℂ := rotBackVecQ (elimPlaneRotations d β p q) q

theorem qrStepVecQ_def {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
    qrStepVecQ d β p q = rotBackVecQ (elimPlaneRotations d β p q) q := by rfl

/-- Orthogonal similarity preserves the characteristic polynomial of any complex square matrix. -/
theorem charpoly_orthogonal_conj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ orthogonalGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (U * M * Uᵀ).charpoly = M.charpoly := by
  rw [mem_orthogonalGroup_iff'] at hU
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Class $\mathcal{F}$ closure of the complex symmetric part under one $O(n)$ QR step. -/
theorem symmFromGenerators_qrStep_eq {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) :
    symmFromGenerators (qrStepDiag d β p q) (qrStepSuperdiag d β p q)
        (qrStepVecP d β p q) (qrStepVecQ d β p q) =
      elimOrthogonalMatrix d β p q * symmFromGenerators d β p q *
        (elimOrthogonalMatrix d β p q)ᵀ := by
  let A := symmFromGenerators d β p q; let Q := elimPlaneRotations d β p q
  let U := elimOrthogonalMatrix d β p q; let B := U * A
  let p' := qrStepVecP d β p q; let q' := qrStepVecQ d β p q
  have hB_eq : B + vecMulVec p' q = U * (A + vecMulVec p q) := by
    dsimp only [B]
    rw [show p' = U *ᵥ p from elimVecP_eq d β p q, Matrix.mul_add, Matrix.mul_vecMulVec]
  have hL : (B + vecMulVec p' q).IsLowerTriangular :=
    hB_eq ▸ isLowerTriangular_elimOrthogonalMatrix_mul h
  have hdB : elimDiag d β p q = fun i ↦ B i i := funext (elimDiag_eq d β p q)
  have hγB : elimSubdiag d β p q = fun k : Fin (n - 1) ↦ B ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩ :=
    funext (elimSubdiag_eq d β p q)
  have hsymm : (U * A * Uᵀ).IsSymm := IsSymm.ext fun i j ↦ by
    have hT : (U * A * Uᵀ)ᵀ = U * A * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_symmFromGenerators d β p q).eq, Matrix.mul_assoc]
    exact congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hT
  have hHess : (U * A * Uᵀ + vecMulVec p' q').IsLowerHessenberg := by
    have hsum : U * A * Uᵀ + vecMulVec p' q' = (B + vecMulVec p' q) * (planeProduct Q)ᵀ := by
      change B * Uᵀ + vecMulVec p' q' = (B + vecMulVec p' q) * Uᵀ
      rw [show q' = U *ᵥ q from rotBackVecQ_eq Q q, Matrix.add_mul, Matrix.vecMulVec_mul,
        Matrix.vecMul_transpose]
    exact hsum ▸ isLowerHessenberg_mul_planeProduct_transpose Q hL
  rw [show qrStepDiag d β p q = fun i ↦ (U * A * Uᵀ) i i from funext (rotBackDiag_eq Q hL hdB hγB),
    show qrStepSuperdiag d β p q =
        fun k : Fin (n - 1) ↦ (U * A * Uᵀ) ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ from
      funext (rotBackSuperdiag_eq Q hL hdB hγB)]
  exact (eq_symmFromGenerators_of_isSymm_of_isLowerHessenberg hsymm hHess).symm

/-- Full Hessenberg similarity identity for one $O(n)$ QR step. -/
theorem qrStep_add_vecMulVec_eq {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) :
    symmFromGenerators (qrStepDiag d β p q) (qrStepSuperdiag d β p q)
        (qrStepVecP d β p q) (qrStepVecQ d β p q) +
      vecMulVec (qrStepVecP d β p q) (qrStepVecQ d β p q) =
      elimOrthogonalMatrix d β p q * (symmFromGenerators d β p q + vecMulVec p q) *
        (elimOrthogonalMatrix d β p q)ᵀ := by
  rw [symmFromGenerators_qrStep_eq h, qrStepVecP_def, elimVecP_eq, qrStepVecQ_def, rotBackVecQ_eq,
    ← elimOrthogonalMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Exact characteristic polynomial invariance under one $O(n)$ complex orthogonal QR step. -/
theorem charpoly_qrStep_eq {n : ℕ} {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {p q : Fin n → ℂ} (h : IsNonIsotropicElimSweep d β p q) :
    (symmFromGenerators (qrStepDiag d β p q) (qrStepSuperdiag d β p q)
        (qrStepVecP d β p q) (qrStepVecQ d β p q) +
      vecMulVec (qrStepVecP d β p q) (qrStepVecQ d β p q)).charpoly =
      (symmFromGenerators d β p q + vecMulVec p q).charpoly := by
  rw [qrStep_add_vecMulVec_eq h]
  exact charpoly_orthogonal_conj (elimOrthogonalMatrix_mem_orthogonalGroup d β p q) _

/-- Concrete $3 \times 3$ witness of a complex symmetric, non-Hermitian matrix in class
$\mathcal{F}$ whose first plane eliminator lies in $\mathrm{SO}_2(\mathbb{C}) \setminus
\mathrm{U}(2)$, satisfying `IsNonIsotropicElimSweep`, class $\mathcal{F}$ closure, and `charpoly`
invariance. -/
theorem exists_nonHermitian_complexQR_witness :
    ∃ (d : Fin 3 → ℂ) (β : Fin 2 → ℂ) (p q : Fin 3 → ℂ),
      let A := symmFromGenerators d β p q; let C := A + vecMulVec p q
      let U := elimOrthogonalMatrix d β p q; let Q1 := elimPlaneRotations d β p q 1
      p ≠ 0 ∧ q ≠ 0 ∧ A.IsSymm ∧ Aᴴ ≠ A ∧
        Q1 ∈ specialOrthogonalGroup (Fin 2) ℂ ∧ Q1ᴴ * Q1 ≠ 1 ∧
        IsNonIsotropicElimSweep d β p q ∧
        symmFromGenerators (qrStepDiag d β p q) (qrStepSuperdiag d β p q)
            (qrStepVecP d β p q) (qrStepVecQ d β p q) +
          vecMulVec (qrStepVecP d β p q) (qrStepVecQ d β p q) = U * C * Uᵀ ∧
        (symmFromGenerators (qrStepDiag d β p q) (qrStepSuperdiag d β p q)
            (qrStepVecP d β p q) (qrStepVecQ d β p q) +
          vecMulVec (qrStepVecP d β p q) (qrStepVecQ d β p q)).charpoly = C.charpoly := by
  let d : Fin 3 → ℂ := ![Complex.I, 2, (1 : ℂ) / 4]; let β : Fin 2 → ℂ := ![1, -Complex.I / 4]
  let p : Fin 3 → ℂ := ![1, Complex.I, 1]; let q : Fin 3 → ℂ := ![1, 1, 1]
  have hst2 : elimSweepStage d β p q 2 = (d, β, β, p, q) := elimSweepStage_of_ge d β p q le_rfl
  have hx1 : elimPivotVec d β p q 1 = ![(3 : ℂ) / 4 * Complex.I, (5 : ℂ) / 4] := by
    ext j; fin_cases j
    · change (elimSweepStage d β p q 2).2.1 1 + (elimSweepStage d β p q 2).2.2.2.1 1 * q 2 = _
      rw [hst2]; simp [β, p, q]; ring
    · change (elimSweepStage d β p q 2).1 2 + (elimSweepStage d β p q 2).2.2.2.1 2 * q 2 = _
      rw [hst2]; simp [d, p, q]; ring
  have hsq1 : (elimPivotVec d β p q 1) 0 ^ 2 + (elimPivotVec d β p q 1) 1 ^ 2 = 1 := by
    rw [hx1]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ((3 : ℂ) / 4 * Complex.I) ^ 2 + ((5 : ℂ) / 4) ^ 2
      _ = (9 : ℂ) / 16 * Complex.I ^ 2 + 25 / 16 := by ring
      _ = 1 := by norm_num
  have hQ1 : elimPlaneRotations d β p q 1 =
      planarComplexRot ((5 : ℂ) / 4) ((3 : ℂ) / 4 * Complex.I) := by
    rw [elimPlaneRotations_def, complexEliminator_def, hsq1, ite_eq_right one_ne_zero,
      Complex.complexSqrt_one, hx1]; simp [div_one]
  have hce : complexEliminator
      ![(elimSweepStage d β p q (1 + 1)).2.1 ⟨1, by omega⟩ +
          (elimSweepStage d β p q (1 + 1)).2.2.2.1 ⟨1, by omega⟩ * q ⟨1 + 1, by omega⟩,
        (elimSweepStage d β p q (1 + 1)).1 ⟨1 + 1, by omega⟩ +
          (elimSweepStage d β p q (1 + 1)).2.2.2.1 ⟨1 + 1, by omega⟩ * q ⟨1 + 1, by omega⟩] =
      elimPlaneRotations d β p q 1 := rfl
  have hst1_d1 : (elimSweepStage d β p q 1).1 1 = (37 : ℂ) / 16 := by
    rw [elimSweepStage_of_lt d β p q (show 1 < 3 - 1 by omega)]; dsimp only [elimStep]
    rw [hce, hQ1]
    change Function.update (Function.update (elimSweepStage d β p q 2).1 1 _) 2 _ 1 = _
    rw [hst2]
    simp only [Fin.isValue, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_self, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, planarComplexRot_apply_zero_zero, planarComplexRot_apply_zero_one, d, β]
    calc (5 : ℂ) / 4 * 2 + -((3 : ℂ) / 4 * Complex.I) * (-Complex.I / 4)
      _ = 5 / 2 + 3 / 16 * Complex.I ^ 2 := by ring
      _ = 37 / 16 := by norm_num
  have hst1_p0 : (elimSweepStage d β p q 1).2.2.2.1 0 = 1 := by
    rw [(elimSweepStage_pq_β d β p q (s := 1) (by omega)).2.1,
      planeSuffixProd_mulVec_of_lt _ 1 p (show (0 : ℕ) < 1 by omega)]; simp [p]
  have hst1_p1 : (elimSweepStage d β p q 1).2.2.2.1 1 = (1 : ℂ) / 2 * Complex.I := by
    rw [(elimSweepStage_pq_β d β p q (s := 1) (by omega)).2.1,
      planeSuffixProd_of_lt _ (show 1 < 3 - 1 by omega),
      planeSuffixProd_of_ge _ (s := 2) le_rfl, Matrix.mul_one]
    change (planeOrthogonal (1 : Fin 3) (by decide) (elimPlaneRotations d β p q 1) *ᵥ p) 1 = _
    rw [planeOrthogonal_mulVec_self, hQ1,
      show p ⟨((1 : Fin 3) : ℕ) + 1, by decide⟩ = 1 from rfl]
    simp only [Fin.isValue, planarComplexRot_apply_zero_zero, planarComplexRot_apply_zero_one, p,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hst1_β0 : (elimSweepStage d β p q 1).2.1 0 = 1 := by
    rw [(elimSweepStage_pq_β d β p q (s := 1) (by omega)).1 0 (by decide)]; simp [β]
  have hx0 : elimPivotVec d β p q 0 = ![2, (37 : ℂ) / 16 + (1 : ℂ) / 2 * Complex.I] := by
    ext j; fin_cases j
    · change (elimSweepStage d β p q 1).2.1 0 + (elimSweepStage d β p q 1).2.2.2.1 0 * q 1 = 2
      rw [hst1_β0, hst1_p0]; simp [q]; norm_num
    · change (elimSweepStage d β p q 1).1 1 + (elimSweepStage d β p q 1).2.2.2.1 1 * q 1 = _
      rw [hst1_d1, hst1_p1]; simp [q]
  have hnoniso : IsNonIsotropicElimSweep d β p q := by
    rw [isNonIsotropicElimSweep_iff]; intro k; fin_cases k <;> dsimp
    · left; rw [hx0]; intro h0; have him := congr_arg Complex.im h0; norm_num [sq] at him
    · left; rw [hsq1]; exact one_ne_zero
  refine ⟨d, β, p, q, ?_, ?_, isSymm_symmFromGenerators d β p q, ?_,
    complexEliminator_mem_specialOrthogonalGroup _, ?_, hnoniso,
    qrStep_add_vecMulVec_eq hnoniso, charpoly_qrStep_eq hnoniso⟩
  · intro hp; have h0 := congr_fun hp 0; norm_num [p] at h0
  · intro hq; have h0 := congr_fun hq 0; norm_num [q] at h0
  · intro hH
    have h00 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hH
    simp only [Matrix.conjTranspose_apply, symmFromGenerators_apply_diag, d, Fin.isValue,
      Matrix.cons_val_zero] at h00
    have him := congr_arg Complex.im h00; norm_num at him
  · intro hU
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hU
    rw [hQ1] at h00
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      planarComplexRot_apply_zero_zero, planarComplexRot_apply_one_zero, Matrix.one_apply_eq] at h00
    have hre := congr_arg Complex.re h00; norm_num at hre

end Matrix

end
