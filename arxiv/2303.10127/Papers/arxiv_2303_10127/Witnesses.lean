module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Francesco Bullo,
   "Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks",
   arXiv:2303.10127 (v2), https://arxiv.org/abs/2303.10127, DOI:
   https://doi.org/10.1109/LCSYS.2023.3275169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10127.AtMostUniqueness

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import PaperLib.Analysis.Matrix.AscendingWeyl

/-!
# Concrete Non-Vacuity Witnesses and Formalization-Note Counterexamples

1. **Joint intended-domain non-vacuity witnesses (`nonvacuity_k3_synchronous_state`,
   `nonvacuity_k3_nontrivial_phase_synchronous_state`)**:
   instantiate `SimpleGraph`, `IsPositiveGraphWeight`, `OrientedEdgeSet`, `GraphCycle`,
   `CycleSpaceData`, `ConsensusBasisMatrix`, and `IsSynchronousState` on the cyclic 3-oscillator
   complete graph $K_3$ (`Fin 3`) with unit weights, $\varphi = \pi / 6$, $\gamma = \pi / 12$,
   winding vector $u = 0$, and synchronous states $x_s = 0$ (and $x_s = (0, \pi / 12, 0)$ with
   $\omega^s = 1$), verifying that all hypotheses of Theorem 3 (`consensusLogNorm_ksJacobian_le`),
   Lemma 5 (`atMostUnique_fixedPoint_*`), and Theorem 4
   (`atMostUnique_synchronousState_in_cohesiveWindingCell`) hold simultaneously.
2. **Formal counterexamples for `## Formalization Notes` in `README.md`** on connected unit-weight
   graphs $K_2$ (`Fin 2`):
   - `erratum_eq19_even_jacobian_sign`: `\label{eq:jace}` (Eq. 23, `main.tex:366–372`) prints
     negated signs for $Df^e(x)$, violating $Df = Df^o + Df^e$ (Eq. 24).
   - `erratum_thm3_boundary_frustration`: Theorem 3 includes $\varphi = 0$
     (dividing by $\tan 0 = 0$ in Eq. 34, `\label{eq:max_cohes}`) and $\varphi = \pi / 2$ (where
     $\mu_{2,\Pi_n}(Df(0)) = 0 \not< 0$).
   - `erratum_unnumbered_contraction_rate_sign`: the unnumbered contraction-rate formula
     after Theorem 3 has a reversed numerator sign $(d_{\max}^2 \tan^2\varphi - \lambda_2)$ and
     evaluates to a strictly negative number on $K_2$ at $\varphi = \pi / 6$, $\gamma = \pi / 3$.
   - `erratum_pug_boundary_strict_inequality`: the image of $\Gamma(u, \gamma)$ (Section II-B,
     non-strict $|\mathrm{d}_{\mathrm{cc}}| \le \gamma$) under $\mathrm{proj}_u$ lands in the
     closed polytope $\overline{P}_{u,\gamma}$ rather than the strict polytope $P_{u,\gamma}$
     (Eq. 41, Appendix A).
   - `erratum_eq20_odd_jacobian_eigenvalue_sign`: Eq. (26) (`main.tex:395`) omits the minus signs
     in $\mu_{2,\Pi_n}(Df^o(x)) = -\lambda_2(-Df^o(x))$.
-/

@[expose] public section

namespace Papers.arxiv_2303_10127

open Matrix SimpleGraph

section K3NonVacuity

/-- Unit edge weights on the complete graph `K_3 = (⊤ : SimpleGraph (Fin 3))`. -/
def k3Weight (i j : Fin 3) : ℝ :=
  if i = j then 0 else 1

lemma isPositiveGraphWeight_k3 : IsPositiveGraphWeight (⊤ : SimpleGraph (Fin 3)) k3Weight where
  symm i j := by
    dsimp [k3Weight]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  pos_of_adj {i j} hadj := by
    have hne : i ≠ j := (⊤ : SimpleGraph (Fin 3)).ne_of_adj hadj
    simp [k3Weight, hne]
  zero_of_not_adj {i j} hnot := by
    have heq : i = j := by
      by_contra hne
      exact hnot ((top_adj i j).2 hne)
    simp [k3Weight, heq]

lemma connected_k3 : (⊤ : SimpleGraph (Fin 3)).Connected where
  preconnected i j := by
    by_cases h : i = j
    · subst h; exact Reachable.refl i
    · exact Adj.reachable ((top_adj i j).2 h)
  nonempty := ⟨0⟩

/-- Oriented edge source map on `K_3`: `e_0 = (0, 1)`, `e_1 = (1, 2)`, `e_2 = (2, 0)`. -/
def k3Src : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- Oriented edge target map on `K_3`: `e_0 = (0, 1)`, `e_1 = (1, 2)`, `e_2 = (2, 0)`. -/
def k3Dst : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

lemma orientedEdgeSet_k3 : OrientedEdgeSet (⊤ : SimpleGraph (Fin 3)) k3Src k3Dst where
  adj e := by
    fin_cases e <;> decide
  exists_unique_edge {i j} hadj := by
    have hne : i ≠ j := (top_adj i j).1 hadj
    fin_cases i <;> fin_cases j <;> simp at hne
    · refine ⟨0, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      fin_cases y <;> simp [k3Src, k3Dst] at hy ⊢
    · refine ⟨2, Or.inr ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      fin_cases y <;> simp [k3Src, k3Dst] at hy ⊢
    · refine ⟨0, Or.inr ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      fin_cases y <;> simp [k3Src, k3Dst] at hy ⊢
    · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      fin_cases y <;> simp [k3Src, k3Dst] at hy ⊢
    · refine ⟨2, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      fin_cases y <;> simp [k3Src, k3Dst] at hy ⊢
    · refine ⟨1, Or.inr ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      fin_cases y <;> simp [k3Src, k3Dst] at hy ⊢

/-- Fundamental 3-cycle `(0, 1, 2, 0)` of `K_3`. -/
def k3Cycle : GraphCycle (⊤ : SimpleGraph (Fin 3)) where
  len := 3
  verts := ![0, 1, 2, 0]
  closed := rfl
  adj_step k := by
    fin_cases k <;> decide

/-- Single-cycle family `Unit → GraphCycle K_3`. -/
def k3CycFam : Unit → GraphCycle (⊤ : SimpleGraph (Fin 3)) :=
  fun _ ↦ k3Cycle

/-- Cycle-space incidence data `(C_Σ, C_Σ†)` on `K_3` with `C_Σ = [1, 1, 1]` and
`C_Σ† = (1 / 3) [1, 1, 1]ᵀ`. -/
noncomputable def k3CycleSpaceData :
    CycleSpaceData (⊤ : SimpleGraph (Fin 3)) k3Src k3Dst k3CycFam where
  oriented := orientedEdgeSet_k3
  C := Matrix.of fun (_ : Unit) (_ : Fin 3) ↦ (1 : ℝ)
  C_dag := Matrix.of fun (_ : Fin 3) (_ : Unit) ↦ (1 : ℝ) / 3
  C_mul_inc_transpose := by
    ext r i
    fin_cases r; fin_cases i <;>
      simp [Matrix.mul_apply, orientedIncMatrix_apply, k3Src, k3Dst, Fin.sum_univ_three]
  ker_C_le_range_inc_transpose ξ hCξ := by
    have hsum : ξ 0 + ξ 1 + ξ 2 = 0 := by
      have h0 := congrFun hCξ ()
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using h0
    let y : Fin 3 → ℝ
      | 0 => 0
      | 1 => -ξ 0
      | 2 => -ξ 0 - ξ 1
    refine ⟨y, ?_⟩
    ext e
    rw [orientedIncMatrix_transpose_mulVec orientedEdgeSet_k3]
    fin_cases e
    · simp [y, k3Src, k3Dst]
    · simp [y, k3Src, k3Dst]
    · change y 2 - y 0 = ξ 2
      dsimp [y]; linarith
  C_mul_C_dag := by
    ext r s
    fin_cases r; fin_cases s
    simp [Matrix.mul_apply]
  C_mul_edgeDcc x := by
    ext r
    fin_cases r
    have hw := two_pi_mul_windingNumber k3Cycle x
    have hw_sum :
        (∑ j : Fin 3, dcc (x (k3Cycle.verts j.castSucc)) (x (k3Cycle.verts j.succ))) =
          dcc (x 0) (x 1) + dcc (x 1) (x 2) + dcc (x 2) (x 0) := by
      rw [Fin.sum_univ_three]
      rfl
    have hmul : (Matrix.of (fun (_ : Unit) (_ : Fin 3) ↦ (1 : ℝ)) *ᵥ
        edgeDcc k3Src k3Dst x) () =
        dcc (x 0) (x 1) + dcc (x 1) (x 2) + dcc (x 2) (x 0) := by
      simp [Matrix.mulVec, dotProduct, edgeDcc_apply, k3Src, k3Dst, Fin.sum_univ_three, add_assoc]
    simp only [Pi.smul_apply, smul_eq_mul, windingVector_apply, k3CycFam]
    exact hmul.trans (hw_sum.symm.trans hw.symm)
  exists_lift_of_cycle_int ξ u hCu := by
    have hsum : ξ 0 + ξ 1 + ξ 2 = 2 * Real.pi * (u () : ℝ) := by
      have h0 := congrFun hCu ()
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using h0
    let x : Fin 3 → ℝ
      | 0 => 0
      | 1 => -ξ 0
      | 2 => -ξ 0 - ξ 1
    refine ⟨x, fun e ↦ ?_⟩
    fin_cases e
    · exact ⟨0, by simp [x, k3Src, k3Dst]⟩
    · exact ⟨0, by simp [x, k3Src, k3Dst]⟩
    · refine ⟨u (), ?_⟩
      change ξ 2 = x 2 - x 0 + 2 * Real.pi * (u () : ℝ)
      dsimp [x]; linarith

lemma maxWeightedDeg_k3 : maxWeightedDeg k3Weight = 2 := by
  have hdeg : ∀ i : Fin 3, weightedDeg k3Weight i = 2 := by
    intro i
    fin_cases i <;> simp [weightedDeg_apply, k3Weight, Fin.sum_univ_three] <;> norm_num
  have hle : maxWeightedDeg k3Weight ≤ 2 := by
    rw [maxWeightedDeg_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [hdeg i]
  have hge : 2 ≤ maxWeightedDeg k3Weight := by
    calc (2 : ℝ) = weightedDeg k3Weight 0 := (hdeg 0).symm
      _ ≤ maxWeightedDeg k3Weight :=
          Finset.le_sup' (f := weightedDeg k3Weight) (Finset.mem_univ (0 : Fin 3))
  linarith

private lemma maxEigenvalue_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (c : ℝ) (hH : (c • (1 : Matrix n n ℝ)).IsHermitian) :
    hH.maxEigenvalue = c := by
  rw [hH.maxEigenvalue_def]
  have heig : ∀ r : n, hH.eigenvalues r = c := fun r ↦ by
    have hv := hH.mulVec_eigenvectorBasis r
    have h1 : (c • (1 : Matrix n n ℝ)) *ᵥ ⇑(hH.eigenvectorBasis r) =
        c • ⇑(hH.eigenvectorBasis r) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1] at hv
    have hne : (hH.eigenvectorBasis r : n → ℝ) ≠ 0 := by
      intro h0
      have hn := hH.eigenvectorBasis.norm_eq_one r
      have hzero : hH.eigenvectorBasis r = 0 := by
        ext j; exact congrFun h0 j
      rw [hzero, norm_zero] at hn
      exact zero_ne_one hn
    exact smul_left_injective ℝ hne hv.symm
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH]
  exact heig _

lemma algebraicConnectivity_k3_eq_three :
    algebraicConnectivity isPositiveGraphWeight_k3 (by decide : 2 ≤ Fintype.card (Fin 3)) = 3 := by
  let b := defaultConsensusBasisMatrix (Fin 3) (by decide : 2 ≤ Fintype.card (Fin 3))
  have hL : ∀ (v : Fin 3 → ℝ), (∑ i : Fin 3, v i = 0) →
      dotProduct v (weightedLaplacian k3Weight *ᵥ v) = 3 * ∑ i : Fin 3, v i ^ 2 := by
    intro v hv
    have hsum : v 0 + v 1 + v 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hv
    have hquad : dotProduct v (weightedLaplacian k3Weight *ᵥ v) =
        (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 := by
      simp [dotProduct, weightedLaplacian_apply, weightedDeg_apply, k3Weight, Matrix.mulVec,
        Fin.sum_univ_three]
      ring
    rw [hquad, Fin.sum_univ_three]
    linear_combination -(v 0 + v 1 + v 2) * hsum
  have hquad_z : ∀ z : Fin (Fintype.card (Fin 3) - 1) → ℝ,
      dotProduct z ((b.R * weightedLaplacian k3Weight * b.Rᵀ) *ᵥ z) =
        dotProduct z (((3 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
          (Fin (Fintype.card (Fin 3) - 1)) ℝ)) *ᵥ z) := by
    intro z
    set y : Fin 3 → ℝ := b.Rᵀ *ᵥ z
    have hy_orth : ∑ i : Fin 3, y i = 0 := by
      have hp : consensusProj (Fin 3) *ᵥ y = y := by
        calc consensusProj (Fin 3) *ᵥ (b.Rᵀ *ᵥ z)
          _ = (b.Rᵀ * b.R * b.Rᵀ) *ᵥ z := by rw [b.proj_eq, Matrix.mulVec_mulVec]
          _ = (b.Rᵀ * (b.R * b.Rᵀ)) *ᵥ z := by rw [Matrix.mul_assoc]
          _ = y := by rw [b.orthonormal_rows, Matrix.mul_one]
      rw [← hp]
      simp only [consensusProj_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hnorm_y : ∑ i : Fin 3, y i ^ 2 = dotProduct z z := by
      have hdot : dotProduct y y = dotProduct z z := by
        calc dotProduct (b.Rᵀ *ᵥ z) (b.Rᵀ *ᵥ z)
          _ = dotProduct (z ᵥ* b.R) (b.Rᵀ *ᵥ z) := by rw [Matrix.mulVec_transpose]
          _ = dotProduct z (b.R *ᵥ (b.Rᵀ *ᵥ z)) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = dotProduct z ((b.R * b.Rᵀ) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct z z := by rw [b.orthonormal_rows, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot
    have hquad_y : dotProduct z ((b.R * weightedLaplacian k3Weight * b.Rᵀ) *ᵥ z) =
        dotProduct y (weightedLaplacian k3Weight *ᵥ y) := by
      have h1 : (b.R * weightedLaplacian k3Weight * b.Rᵀ) *ᵥ z =
          b.R *ᵥ (weightedLaplacian k3Weight *ᵥ y) := by
        dsimp [y]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hquad_y, hL y hy_orth, hnorm_y, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hM_eq : b.R * weightedLaplacian k3Weight * b.Rᵀ =
      (3 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
        (Fin (Fintype.card (Fin 3) - 1)) ℝ) := by
    set M := b.R * weightedLaplacian k3Weight * b.Rᵀ
    set N := (3 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
      (Fin (Fintype.card (Fin 3) - 1)) ℝ)
    have hM_symm : Mᵀ = M := by
      have hHL := (isHermitian_weightedLaplacian isPositiveGraphWeight_k3).eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hHL
      dsimp [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHL,
        Matrix.mul_assoc]
    have hN_symm : Nᵀ = N := by
      rw [Matrix.transpose_smul, Matrix.transpose_one]
    ext i j
    have hpol : ∀ (u v : Fin (Fintype.card (Fin 3) - 1) → ℝ),
        dotProduct u (M *ᵥ v) = dotProduct u (N *ᵥ v) := by
      intro u v
      have hplus := hquad_z (u + v)
      have hminus := hquad_z (u - v)
      have hM_uv : dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
        calc dotProduct u (M *ᵥ v)
          _ = dotProduct (Mᵀ *ᵥ u) v := by
                rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ = dotProduct (M *ᵥ u) v := by rw [hM_symm]
          _ = dotProduct v (M *ᵥ u) := dotProduct_comm _ _
      have hN_uv : dotProduct u (N *ᵥ v) = dotProduct v (N *ᵥ u) := by
        calc dotProduct u (N *ᵥ v)
          _ = dotProduct (Nᵀ *ᵥ u) v := by
                rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ = dotProduct (N *ᵥ u) v := by rw [hN_symm]
          _ = dotProduct v (N *ᵥ u) := dotProduct_comm _ _
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
        add_dotProduct, sub_dotProduct] at hplus hminus
      rw [hM_uv, hN_uv] at hplus hminus ⊢
      linarith [hplus, hminus]
    have hij := hpol (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using hij
  have hneg := consensusLogNorm_neg_weightedLaplacian isPositiveGraphWeight_k3 connected_k3
    (by decide : 2 ≤ Fintype.card (Fin 3))
  have hred_eq : b.R * (-weightedLaplacian k3Weight) * b.Rᵀ +
      (b.R * (-weightedLaplacian k3Weight) * b.Rᵀ)ᴴ =
      (-6 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
        (Fin (Fintype.card (Fin 3) - 1)) ℝ) := by
    have hLT : (weightedLaplacian k3Weight)ᵀ = weightedLaplacian k3Weight := by
      have hHL := (isHermitian_weightedLaplacian isPositiveGraphWeight_k3).eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hHL
    calc b.R * (-weightedLaplacian k3Weight) * b.Rᵀ +
          (b.R * (-weightedLaplacian k3Weight) * b.Rᵀ)ᴴ
      _ = b.R * (-weightedLaplacian k3Weight + (-weightedLaplacian k3Weight)ᵀ) * b.Rᵀ := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
              Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
              ← Matrix.add_mul, ← Matrix.mul_add]
      _ = b.R * ((-2 : ℝ) • weightedLaplacian k3Weight) * b.Rᵀ := by
            congr 2
            rw [Matrix.transpose_neg, hLT]
            ext i j
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (-2 : ℝ) • (b.R * weightedLaplacian k3Weight * b.Rᵀ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (-2 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
            (Fin (Fintype.card (Fin 3) - 1)) ℝ)) := by rw [hM_eq]
      _ = (-6 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
            (Fin (Fintype.card (Fin 3) - 1)) ℝ) := by rw [smul_smul]; norm_num
  have : Nonempty (Fin (Fintype.card (Fin 3) - 1)) := ⟨⟨0, by decide⟩⟩
  have hH6 : ((-6 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 3) - 1))
      (Fin (Fintype.card (Fin 3) - 1)) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  have haux : ∀ (A : Matrix (Fin (Fintype.card (Fin 3) - 1))
      (Fin (Fintype.card (Fin 3) - 1)) ℝ) (hA : A.IsHermitian),
      A = (-6 : ℝ) • 1 → hA.maxEigenvalue = hH6.maxEigenvalue := by
    rintro A hA rfl; rfl
  have hhalf := consensusLogNorm_eq_half_maxEigenvalue b (-weightedLaplacian k3Weight)
  have hmax6 : hH6.maxEigenvalue = -6 := maxEigenvalue_smul_one (-6) hH6
  have hmax := (haux _ (Matrix.isHermitian_add_transpose
    (b.R * (-weightedLaplacian k3Weight) * b.Rᵀ)) hred_eq).trans hmax6
  rw [hhalf, hmax] at hneg
  linarith

/-- **Joint intended-domain non-vacuity witness**: on the cyclic 3-oscillator graph `K_3`
(`Fin 3`) with unit weights, `φ = π / 6`, `γ = π / 12`, winding vector `u = 0`, and
synchronous state `xs = 0`, every hypothesis of Theorem 3, Lemma 5, and Theorem 4 is jointly
satisfied, yielding strict negative consensus logarithmic norm of `Df(0)` and uniqueness of the
synchronous state in `Γ(0, π / 12)`. -/
theorem nonvacuity_k3_synchronous_state :
    let hw := isPositiveGraphWeight_k3
    let hcard : 2 ≤ Fintype.card (Fin 3) := by decide
    let φ : ℝ := Real.pi / 6
    let γ : ℝ := Real.pi / 12
    let xs : Fin 3 → ℝ := 0
    (0 < φ ∧ φ < Real.pi / 2) ∧
    (0 < γ ∧ γ < maxCohesivenessAngle hw hcard φ) ∧
    xs ∈ cohesiveWindingCell k3CycFam 0 γ ∧
    IsSynchronousState k3Weight 0 φ xs 0 ∧
    consensusLogNorm (ksJacobian k3Weight φ xs) ≤ -semicontractionRate hw hcard φ γ ∧
    ∀ (xt : Fin 3 → ℝ) (ωt : ℝ),
      xt ∈ cohesiveWindingCell k3CycFam 0 γ →
      IsSynchronousState k3Weight 0 φ xt ωt →
      ∃ (ρ : ℝ) (ℓ : Fin 3 → ℤ), ∀ i : Fin 3, xs i - xt i = ρ + 2 * Real.pi * (ℓ i : ℝ) := by
  intro hw hcard φ γ xs
  have hφ0 : 0 < φ := by dsimp [φ]; positivity
  have hφpi : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγlt : γ < maxCohesivenessAngle hw hcard φ := by
    have htan_φ : Real.tan φ = 1 / Real.sqrt 3 := by
      dsimp [φ]; exact Real.tan_pi_div_six
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hratio : Real.tan φ <
        algebraicConnectivity hw hcard / (maxWeightedDeg k3Weight * Real.tan φ) := by
      rw [maxWeightedDeg_k3, algebraicConnectivity_k3_eq_three, htan_φ]
      have h1 : (1 / Real.sqrt 3) < 3 / (2 * (1 / Real.sqrt 3)) := by
        have hpos_den : 0 < 2 * (1 / Real.sqrt 3) := by positivity
        rw [div_lt_div_iff₀ hsqrt3_pos hpos_den]
        calc 1 * (2 * (1 / Real.sqrt 3))
          _ = 2 / Real.sqrt 3 := by ring
          _ < 3 * Real.sqrt 3 := by
              rw [div_lt_iff₀ hsqrt3_pos]
              nlinarith [hsqrt3_sq]
      exact h1
    have hγ_lt_φ : γ < φ := by dsimp [γ, φ]; linarith [Real.pi_pos]
    have htan_γ : Real.tan γ < Real.tan φ :=
      Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hγ0.le hφpi hγ_lt_φ
    have hγ_neg_pi2 : -(Real.pi / 2) < γ := by dsimp [γ]; linarith [Real.pi_pos]
    have hγ_pos_pi2 : γ < Real.pi / 2 := hγ_lt_φ.trans hφpi
    calc γ = Real.arctan (Real.tan γ) := (Real.arctan_tan hγ_neg_pi2 hγ_pos_pi2).symm
      _ < Real.arctan (algebraicConnectivity hw hcard / (maxWeightedDeg k3Weight * Real.tan φ)) :=
          Real.arctan_strictMono (htan_γ.trans hratio)
      _ = maxCohesivenessAngle hw hcard φ := rfl
  have hdcc0 : dcc 0 0 = 0 := by
    refine (eq_dcc_of_mem_Ico (k := 0) (by norm_num) ?_).symm
    simp only [Set.mem_Ico]
    constructor <;> linarith [Real.pi_pos]
  have hxs_mem : xs ∈ cohesiveWindingCell k3CycFam 0 γ := by
    refine ⟨?_, ?_⟩
    · ext r
      fin_cases r
      have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by
        field_simp [Real.pi_ne_zero]
      simp [windingVector_apply, windingNumber_def, k3CycFam, k3Cycle, xs, hdiv]
      norm_num
    · intro i j _
      simp [xs, hdcc0, hγ0.le]
  have hxs_sync : IsSynchronousState k3Weight 0 φ xs 0 := by
    intro i
    simp [ksField_apply, xs]
  refine ⟨⟨hφ0, hφpi⟩, ⟨hγ0, hγlt⟩, hxs_mem, hxs_sync, ?_, ?_⟩
  · exact consensusLogNorm_ksJacobian_le hw connected_k3 hcard hφ0 hφpi hγ0 hγlt hxs_mem.2
  · intro xt ωt hxt hsync_t
    exact atMostUnique_synchronousState_in_cohesiveWindingCell
      k3CycleSpaceData hw connected_k3 hcard 0 hφ0 hφpi hγ0 hγlt 0 hxs_mem hxt hxs_sync hsync_t

/-- **Non-trivial phase and non-zero synchronous frequency witness on `K_3`**:
for `xs = ![0, π / 12, 0]` (non-constant across vertices) and natural frequencies
`ω_i = 1 + ∑_j w_{ij} (sin(xs_i - xs_j - φ) + sin φ)` at `φ = π / 6`, `γ = π / 12`, `xs` is a
frequency synchronous state with non-zero synchronous frequency `ω^s = 1`, lies in `Γ(0, π / 12)`,
satisfies strict negative consensus log-seminorm, and is unique in `Γ(0, π / 12)`. -/
theorem nonvacuity_k3_nontrivial_phase_synchronous_state :
    let hw := isPositiveGraphWeight_k3
    let hcard : 2 ≤ Fintype.card (Fin 3) := by decide
    let φ : ℝ := Real.pi / 6
    let γ : ℝ := Real.pi / 12
    let xs : Fin 3 → ℝ := ![0, Real.pi / 12, 0]
    let ω : Fin 3 → ℝ := fun i ↦
      1 + ∑ j : Fin 3, k3Weight i j * (Real.sin (xs i - xs j - φ) + Real.sin φ)
    xs 0 ≠ xs 1 ∧
    xs ∈ cohesiveWindingCell k3CycFam 0 γ ∧
    IsSynchronousState k3Weight ω φ xs 1 ∧
    consensusLogNorm (ksJacobian k3Weight φ xs) ≤ -semicontractionRate hw hcard φ γ ∧
    ∀ (xt : Fin 3 → ℝ) (ωt : ℝ),
      xt ∈ cohesiveWindingCell k3CycFam 0 γ →
      IsSynchronousState k3Weight ω φ xt ωt →
      ∃ (ρ : ℝ) (ℓ : Fin 3 → ℤ), ∀ i : Fin 3, xs i - xt i = ρ + 2 * Real.pi * (ℓ i : ℝ) := by
  intro hw hcard φ γ xs ω
  have hφ0 : 0 < φ := by dsimp [φ]; positivity
  have hφpi : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγlt : γ < maxCohesivenessAngle hw hcard φ :=
    (nonvacuity_k3_synchronous_state).2.1.2
  have hdcc0 : dcc 0 0 = 0 := by
    refine (eq_dcc_of_mem_Ico (k := 0) (by norm_num) ?_).symm
    simp only [Set.mem_Ico]; constructor <;> linarith [Real.pi_pos]
  have hdcc_pos : dcc (Real.pi / 12) 0 = Real.pi / 12 := by
    refine (eq_dcc_of_mem_Ico (k := 0) (by ring) ?_).symm
    simp only [Set.mem_Ico]; constructor <;> linarith [Real.pi_pos]
  have hdcc_neg : dcc 0 (Real.pi / 12) = -(Real.pi / 12) := by
    refine (eq_dcc_of_mem_Ico (k := 0) (by ring) ?_).symm
    simp only [Set.mem_Ico]; constructor <;> linarith [Real.pi_pos]
  have hxs_mem : xs ∈ cohesiveWindingCell k3CycFam 0 γ := by
    refine ⟨?_, ?_⟩
    · ext r
      fin_cases r
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hw_eq : 2 * Real.pi * (windingNumber k3Cycle xs : ℝ) =
          dcc (xs 0) (xs 1) + dcc (xs 1) (xs 2) + dcc (xs 2) (xs 0) := by
        have h1 := two_pi_mul_windingNumber k3Cycle xs
        change 2 * Real.pi * (windingNumber k3Cycle xs : ℝ) =
          ∑ j : Fin 3, dcc (xs (k3Cycle.verts j.castSucc)) (xs (k3Cycle.verts j.succ)) at h1
        rw [Fin.sum_univ_three] at h1
        exact h1
      have hx0 : xs 0 = 0 := rfl
      have hx1 : xs 1 = Real.pi / 12 := rfl
      have hx2 : xs 2 = 0 := rfl
      have hsum0 : dcc (xs 0) (xs 1) + dcc (xs 1) (xs 2) + dcc (xs 2) (xs 0) = 0 := by
        rw [hx0, hx1, hx2, hdcc_neg, hdcc_pos, hdcc0]
        ring
      rw [hsum0] at hw_eq
      have hcast0 : (windingNumber k3Cycle xs : ℝ) = 0 :=
        (mul_eq_zero.mp hw_eq).resolve_left h2pi_ne
      exact Int.cast_eq_zero.mp hcast0
    · intro i j hadj
      have hne : i ≠ j := (top_adj i j).1 hadj
      fin_cases i <;> fin_cases j <;> simp at hne
      · simp [xs, hdcc_neg, abs_neg, abs_of_pos hγ0, γ]
      · simp [xs, hdcc0, hγ0.le, γ]
      · simp [xs, hdcc_pos, abs_of_pos hγ0, γ]
      · simp [xs, hdcc_pos, abs_of_pos hγ0, γ]
      · simp [xs, hdcc0, hγ0.le, γ]
      · simp [xs, hdcc_neg, abs_neg, abs_of_pos hγ0, γ]
  have hxs_sync : IsSynchronousState k3Weight ω φ xs 1 := by
    intro i
    simp [ksField_apply, ω]
  refine ⟨?_, hxs_mem, hxs_sync, ?_, ?_⟩
  · change (0 : ℝ) ≠ Real.pi / 12
    linarith [Real.pi_pos]
  · exact consensusLogNorm_ksJacobian_le hw connected_k3 hcard hφ0 hφpi hγ0 hγlt hxs_mem.2
  · intro xt ωt hxt hsync_t
    exact atMostUnique_synchronousState_in_cohesiveWindingCell
      k3CycleSpaceData hw connected_k3 hcard ω hφ0 hφpi hγ0 hγlt 0 hxs_mem hxt hxs_sync hsync_t

end K3NonVacuity

section ErrataCounterexamples

/-- Unit edge weights on the connected 2-vertex complete graph `K_2 = (⊤ : SimpleGraph (Fin 2))`. -/
def k2Weight (i j : Fin 2) : ℝ :=
  if i = j then 0 else 1

lemma isPositiveGraphWeight_k2 : IsPositiveGraphWeight (⊤ : SimpleGraph (Fin 2)) k2Weight where
  symm i j := by
    dsimp [k2Weight]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  pos_of_adj {i j} hadj := by
    have hne : i ≠ j := (⊤ : SimpleGraph (Fin 2)).ne_of_adj hadj
    simp [k2Weight, hne]
  zero_of_not_adj {i j} hnot := by
    have heq : i = j := by
      by_contra hne
      exact hnot ((top_adj i j).2 hne)
    simp [k2Weight, heq]

lemma connected_k2 : (⊤ : SimpleGraph (Fin 2)).Connected where
  preconnected i j := by
    by_cases h : i = j
    · subst h; exact Reachable.refl i
    · exact Adj.reachable ((top_adj i j).2 h)
  nonempty := ⟨0⟩

/-- The negated even Jacobian matrix printed verbatim in `\label{eq:jace}` (Eq. 23,
`main.tex:366–372`). -/
noncomputable def printedKsEvenJacobian {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (φ : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      ∑ k : V, w i k * Real.sin φ * Real.sin (x i - x k)
    else
      -w i j * Real.sin φ * Real.sin (x i - x j)

/-- **Formalization note 1 counterexample (`main.tex:366–372`, `\label{eq:jace}`, Eq. 23)**:
on the connected unit-weight graph `K_2` with `φ = π / 2` and `x = ![0, π / 2]`, the printed
even Jacobian `printedKsEvenJacobian` satisfies `Df^o(x) + printedKsEvenJacobian(x) ≠ Df(x)`
(Eq. 24; entry `(0, 1)` is `+1` instead of `-1`), whereas `ksOddJacobian + ksEvenJacobian =
ksJacobian`. -/
theorem erratum_eq19_even_jacobian_sign :
    let x : Fin 2 → ℝ := ![0, Real.pi / 2]
    let φ : ℝ := Real.pi / 2
    ksOddJacobian k2Weight φ x + printedKsEvenJacobian k2Weight φ x ≠
      ksJacobian k2Weight φ x := by
  intro x φ h
  have h01 := congrFun (congrFun h 0) 1
  simp [ksOddJacobian_apply, printedKsEvenJacobian, ksJacobian_apply, ksEvenJacobian_apply,
    k2Weight, x, φ, Real.cos_pi_div_two, Real.sin_pi_div_two] at h01
  norm_num at h01

/-- **Erratum 2 counterexample (`main.tex:454–461`, Theorem 3 boundary `φ = π / 2`)**:
at the upper frustration endpoint `φ = π / 2` included in Theorem 3 (`φ ∈ [0, π / 2]`), on the
connected unit-weight graph `K_2` with `γ = π / 4` and `x = 0 ∈ Δ_G(γ)`, the total Jacobian
`Df(0)` is skew-symmetric and satisfies `μ_{2,Π_n}(Df(0)) = 0`, so strong infinitesimal
semicontraction (`μ_{2,Π_n}(Df(x)) ≤ -c < 0`) fails at `φ = π / 2`. -/
theorem erratum_thm3_boundary_frustration :
    let γ : ℝ := Real.pi / 4
    let x : Fin 2 → ℝ := 0
    x ∈ cohesiveSet (⊤ : SimpleGraph (Fin 2)) γ ∧
      consensusLogNorm (ksJacobian k2Weight (Real.pi / 2) x) = 0 := by
  intro γ x
  have hdcc0 : dcc 0 0 = 0 := by
    refine (eq_dcc_of_mem_Ico (k := 0) (by norm_num) ?_).symm
    simp only [Set.mem_Ico]
    constructor <;> linarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · intro i j _
    simp only [x, Pi.zero_apply, hdcc0, abs_zero]
    dsimp [γ]; positivity
  · have hjac : ksJacobian k2Weight (Real.pi / 2) x =
        ksEvenJacobian k2Weight (Real.pi / 2) x := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ksJacobian_apply, ksOddJacobian_apply, ksEvenJacobian_apply, k2Weight, x,
          Real.cos_pi_div_two]
    have hsym0 : ksJacobian k2Weight (Real.pi / 2) x +
        (ksJacobian k2Weight (Real.pi / 2) x)ᵀ = 0 := by
      rw [hjac, ksEvenJacobian_add_transpose_eq_two_smul_diagonal isPositiveGraphWeight_k2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ksEvenJacobian_apply, x]
    let b := defaultConsensusBasisMatrix (Fin 2) (by decide : 2 ≤ Fintype.card (Fin 2))
    have : Nonempty (Fin (Fintype.card (Fin 2) - 1)) := ⟨⟨0, by decide⟩⟩
    rw [consensusLogNorm_eq_half_maxEigenvalue b]
    have hzero : b.R *
        (ksJacobian k2Weight (Real.pi / 2) x + (ksJacobian k2Weight (Real.pi / 2) x)ᵀ) *
        b.Rᵀ = 0 := by
      rw [hsym0, Matrix.mul_zero, Matrix.zero_mul]
    have hH0 : ((0 : ℝ) • (1 : Matrix (Fin (Fintype.card (Fin 2) - 1))
        (Fin (Fintype.card (Fin 2) - 1)) ℝ)).IsHermitian := by
      rw [zero_smul]; exact Matrix.isHermitian_zero
    have haux : ∀ (A : Matrix (Fin (Fintype.card (Fin 2) - 1))
        (Fin (Fintype.card (Fin 2) - 1)) ℝ) (hA : A.IsHermitian),
        A = (0 : ℝ) • 1 → hA.maxEigenvalue = hH0.maxEigenvalue := by
      rintro A hA rfl; rfl
    have h0_max : hH0.maxEigenvalue = 0 := maxEigenvalue_smul_one 0 hH0
    have hzero' : b.R * (ksJacobian k2Weight (Real.pi / 2) x) * b.Rᵀ +
        (b.R * (ksJacobian k2Weight (Real.pi / 2) x) * b.Rᵀ)ᴴ = (0 : ℝ) • 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        ← Matrix.add_mul, ← Matrix.mul_add, hzero, zero_smul]
    have hmax := (haux _ (Matrix.isHermitian_add_transpose
      (b.R * (ksJacobian k2Weight (Real.pi / 2) x) * b.Rᵀ)) hzero').trans h0_max
    rw [hmax, mul_zero]

/-- The unnumbered contraction-rate formula printed verbatim in `main.tex:489–491`. -/
noncomputable def printedContractionRate (dmax lam2 φ γ : ℝ) : ℝ :=
  let gammaBar := Real.arctan (lam2 / (dmax * Real.tan φ))
  Real.cos φ * Real.cos γ * Real.tan (gammaBar - γ) *
    ((dmax ^ 2 * Real.tan φ ^ 2 - lam2) /
      (dmax * Real.tan φ - lam2 * Real.tan (gammaBar - γ)))

/-- **Erratum 3 counterexample (`main.tex:486–492`, unnumbered contraction-rate formula)**:
for `K_2` (`d_max = 1`, `λ_2 = 2`) with `φ = π / 6` and `γ = π / 3` (so `0 < γ < γ̄ = arctan(2√3)`),
the printed contraction-rate formula evaluates to a strictly negative number (`< 0`), whereas a
semicontraction rate `c` must be strictly positive (`> 0`). -/
theorem erratum_unnumbered_contraction_rate_sign :
    printedContractionRate 1 2 (Real.pi / 6) (Real.pi / 3) < 0 := by
  dsimp [printedContractionRate]
  set φ : ℝ := Real.pi / 6
  set γ : ℝ := Real.pi / 3
  set gammaBar : ℝ := Real.arctan (2 / (1 * Real.tan φ))
  have hφ0 : 0 < φ := by dsimp [φ]; positivity
  have hφpi : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγpi : γ < Real.pi / 2 := by dsimp [γ]; linarith [Real.pi_pos]
  have htan_φ : Real.tan φ = 1 / Real.sqrt 3 := by dsimp [φ]; exact Real.tan_pi_div_six
  have htan_γ : Real.tan γ = Real.sqrt 3 := by dsimp [γ]; exact Real.tan_pi_div_three
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos_φ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφpi⟩
  have hcos_γ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγpi⟩
  have hbar_val : 2 / (1 * Real.tan φ) = 2 * Real.sqrt 3 := by
    rw [htan_φ, one_mul]
    field_simp [hsqrt3_pos.ne']
  have hγ_lt_bar : γ < gammaBar := by
    have hlt : Real.tan γ < 2 / (1 * Real.tan φ) := by
      rw [htan_γ, hbar_val]
      linarith
    calc γ = Real.arctan (Real.tan γ) :=
          (Real.arctan_tan (by linarith [Real.pi_pos]) hγpi).symm
      _ < Real.arctan (2 / (1 * Real.tan φ)) := Real.arctan_strictMono hlt
      _ = gammaBar := rfl
  have hbar_lt_pi2 : gammaBar < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hdiff_pos : 0 < gammaBar - γ := sub_pos.mpr hγ_lt_bar
  have hdiff_lt_pi2 : gammaBar - γ < Real.pi / 2 := by linarith
  have htan_diff_pos : 0 < Real.tan (gammaBar - γ) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hdiff_pos hdiff_lt_pi2
  have htan_diff_val : Real.tan (gammaBar - γ) = Real.sqrt 3 / 7 := by
    have hsub := Real.tan_sub (x := gammaBar) (y := γ) (Or.inl ⟨fun k hbar_eq ↦ by
        rcases le_or_gt k 0 with hk | hk
        · rcases eq_or_lt_of_le hk with rfl | hneg
          · simp at hbar_eq
            linarith [hbar_lt_pi2, hbar_eq]
          · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
            nlinarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (2 / (1 * Real.tan φ)), hbar_eq]
        · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (2 / (1 * Real.tan φ)), hbar_eq],
      fun k hγ_eq ↦ by
        rcases le_or_gt k 0 with hk | hk
        · rcases eq_or_lt_of_le hk with rfl | hneg
          · simp at hγ_eq
            linarith [hγpi, hγ_eq]
          · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
            dsimp [γ] at hγ_eq; nlinarith [Real.pi_pos, hγ_eq]
        · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          dsimp [γ] at hγ_eq; nlinarith [Real.pi_pos, hγ_eq]⟩)
    rw [hsub, Real.tan_arctan, hbar_val, htan_γ]
    have hmul : 2 * Real.sqrt 3 * Real.sqrt 3 = 6 := by
      calc 2 * Real.sqrt 3 * Real.sqrt 3 = 2 * (Real.sqrt 3 ^ 2) := by ring
        _ = 6 := by rw [hsqrt3_sq]; norm_num
    rw [hmul]
    ring
  have hnum_neg : 1 ^ 2 * Real.tan φ ^ 2 - 2 < 0 := by
    rw [htan_φ]
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, hsqrt3_sq]
    linarith
  have hden_pos : 0 < 1 * Real.tan φ - 2 * Real.tan (gammaBar - γ) := by
    rw [htan_φ, htan_diff_val]
    have hdiv_pos : 0 < 1 / (7 * Real.sqrt 3) := by positivity
    have hid : 1 * (1 / Real.sqrt 3) - 2 * (Real.sqrt 3 / 7) = 1 / (7 * Real.sqrt 3) := by
      field_simp [hsqrt3_pos.ne']
      linarith [hsqrt3_sq]
    rw [hid]
    exact hdiv_pos
  have hquot_neg :
      (1 ^ 2 * Real.tan φ ^ 2 - 2) / (1 * Real.tan φ - 2 * Real.tan (gammaBar - γ)) < 0 :=
    div_neg_of_neg_of_pos hnum_neg hden_pos
  have hpref_pos : 0 < Real.cos φ * Real.cos γ * Real.tan (gammaBar - γ) := by positivity
  exact mul_neg_of_pos_of_neg hpref_pos hquot_neg

/-- Oriented edge source on `K_2`: `e_0 = (0, 1)`. -/
def k2Src : Unit → Fin 2 := fun _ ↦ 0

/-- Oriented edge target on `K_2`: `e_0 = (0, 1)`. -/
def k2Dst : Unit → Fin 2 := fun _ ↦ 1

lemma orientedEdgeSet_k2 : OrientedEdgeSet (⊤ : SimpleGraph (Fin 2)) k2Src k2Dst where
  adj e := by cases e; decide
  exists_unique_edge {i j} hadj := by
    have hne : i ≠ j := (top_adj i j).1 hadj
    fin_cases i <;> fin_cases j <;> simp at hne
    · exact ⟨(), Or.inl ⟨rfl, rfl⟩, fun y _ ↦ by cases y; rfl⟩
    · exact ⟨(), Or.inr ⟨rfl, rfl⟩, fun y _ ↦ by cases y; rfl⟩

/-- Cycle-space incidence data on the tree `K_2` (`ι_c = Empty`, zero independent cycles). -/
noncomputable def k2CycleSpaceData :
    CycleSpaceData (⊤ : SimpleGraph (Fin 2)) k2Src k2Dst Empty.elim where
  oriented := orientedEdgeSet_k2
  C := Matrix.of fun (r : Empty) _ ↦ Empty.elim r
  C_dag := Matrix.of fun _ (r : Empty) ↦ Empty.elim r
  C_mul_inc_transpose := by ext r; exact Empty.elim r
  ker_C_le_range_inc_transpose ξ _ := by
    let y : Fin 2 → ℝ
      | 0 => 0
      | 1 => -ξ ()
    refine ⟨y, ?_⟩
    ext e
    cases e
    rw [orientedIncMatrix_transpose_mulVec orientedEdgeSet_k2]
    simp [y, k2Src, k2Dst]
  C_mul_C_dag := by ext r; exact Empty.elim r
  C_mul_edgeDcc _ := by ext r; exact Empty.elim r
  exists_lift_of_cycle_int ξ _ _ := by
    let x : Fin 2 → ℝ
      | 0 => 0
      | 1 => -ξ ()
    refine ⟨x, fun e ↦ ?_⟩
    cases e
    exact ⟨0, by simp [x, k2Src, k2Dst]⟩

/-- **Formalization note 4 counterexample (`main.tex:593` vs `main.tex:276`, strict vs
non-strict `P_{u,γ}`)**:
for `K_2` (`ι_c = Empty`) with `γ = π / 4`, the boundary state `x = ![π / 4, 0]` belongs to the
`γ`-cohesive `0`-winding cell `Γ(0, π / 4)` (`|d_cc(x_0, x_1)| = π / 4 ≤ π / 4`), yet its
polytopic projection `proj_0(x)` lies on the boundary of `P_{0, π / 4}` (`|d_cc| = π / 4`), so
`proj_0(x) ∉ P_{0, π / 4}` (strict inequality `< γ` in Eq. 42 fails). -/
theorem erratum_pug_boundary_strict_inequality
    (b : ConsensusBasisMatrix (Fin 2) (Fin 1)) :
    let γ : ℝ := Real.pi / 4
    let x : Fin 2 → ℝ := ![Real.pi / 4, 0]
    x ∈ cohesiveWindingCell (G := (⊤ : SimpleGraph (Fin 2))) Empty.elim Empty.elim γ ∧
      windingProj k2CycleSpaceData b Empty.elim x ∉
        openCohesivePolytope k2CycleSpaceData b Empty.elim γ := by
  intro γ x
  have hx0 : x 0 = Real.pi / 4 := rfl
  have hx1 : x 1 = 0 := rfl
  have hdcc_val : dcc (x 0) (x 1) = Real.pi / 4 := by
    refine (eq_dcc_of_mem_Ico (k := 0) (by rw [hx0, hx1]; ring) ?_).symm
    simp only [Set.mem_Ico]
    constructor <;> linarith [Real.pi_pos]
  have hx_mem :
      x ∈ cohesiveWindingCell (G := (⊤ : SimpleGraph (Fin 2))) Empty.elim Empty.elim γ := by
    refine ⟨by ext r; exact Empty.elim r, ?_⟩
    intro i j hadj
    have hne : i ≠ j := (top_adj i j).1 hadj
    fin_cases i <;> fin_cases j <;> simp at hne
    · change |dcc (x 0) (x 1)| ≤ γ
      rw [hdcc_val, abs_of_pos (by positivity)]
    · have hdcc_rev : dcc (x 1) (x 0) = -(Real.pi / 4) := by
        refine (eq_dcc_of_mem_Ico (k := 0) (by rw [hx0, hx1]; ring) ?_).symm
        simp only [Set.mem_Ico]
        constructor <;> linarith [Real.pi_pos]
      change |dcc (x 1) (x 0)| ≤ γ
      rw [hdcc_rev, abs_neg, abs_of_pos (by positivity)]
  refine ⟨hx_mem, fun hopen ↦ ?_⟩
  have hspec := windingProj_spec k2CycleSpaceData b connected_k2 hx_mem.1
  have he := congrFun hspec ()
  rw [edgeDcc_apply] at he
  dsimp [k2Src, k2Dst] at he
  rw [hdcc_val] at he
  rw [mem_openCohesivePolytope_iff] at hopen
  have hlt := hopen ()
  simp only [Pi.add_apply, he] at hlt
  rw [abs_of_pos (by positivity)] at hlt
  exact lt_irrefl γ hlt

/-- **Formalization note 5 counterexample (`main.tex:395`, Eq. 26, sign slip in
`μ_{2,Π_n}(Df^o(x)) = λ_2(Df^o(x))`)**: on `K_2` with unit weights, `φ = 0`, and `x = 0`,
`Df^o(0) = -L_{K_2}` has strictly negative consensus logarithmic seminorm
`μ_{2,Π_2}(Df^o(0)) = -λ_2(L_{K_2}) < 0`, whereas the second ascending eigenvalue of `Df^o(0)`
is `0`. -/
theorem erratum_eq20_odd_jacobian_eigenvalue_sign :
    let hHerm := isHermitian_ksOddJacobian isPositiveGraphWeight_k2 0 (0 : Fin 2 → ℝ)
    consensusLogNorm (ksOddJacobian k2Weight 0 (0 : Fin 2 → ℝ)) < 0 ∧
      hHerm.eigenvaluesInc ⟨1, by decide⟩ = 0 := by
  intro hHerm
  have hJo_eq : ksOddJacobian k2Weight 0 (0 : Fin 2 → ℝ) = -weightedLaplacian k2Weight := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ksOddJacobian_apply, weightedLaplacian_apply, weightedDeg_apply, k2Weight,
        Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hJo_eq, consensusLogNorm_neg_weightedLaplacian isPositiveGraphWeight_k2 connected_k2
      (by decide : 2 ≤ Fintype.card (Fin 2))]
    exact neg_lt_zero.mpr (algebraicConnectivity_pos isPositiveGraphWeight_k2 connected_k2
      (by decide : 2 ≤ Fintype.card (Fin 2)))
  · have hneg_eq : -ksOddJacobian k2Weight 0 (0 : Fin 2 → ℝ) = weightedLaplacian k2Weight := by
      rw [hJo_eq, neg_neg]
    have hneg_zero : hHerm.neg.eigenvaluesInc ⟨0, by decide⟩ = 0 := by
      rw [Matrix.IsHermitian.eigenvaluesInc_congr hneg_eq hHerm.neg
        (isHermitian_weightedLaplacian isPositiveGraphWeight_k2)]
      exact eigenvaluesInc_weightedLaplacian_zero isPositiveGraphWeight_k2 (by decide)
    have heig := hHerm.eigenvaluesInc_neg ⟨0, by decide⟩
    have hrev : (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))).rev = ⟨1, by decide⟩ := rfl
    rw [hrev] at heig
    linarith

end ErrataCounterexamples

end Papers.arxiv_2303_10127
