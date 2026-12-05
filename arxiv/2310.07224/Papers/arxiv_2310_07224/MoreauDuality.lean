module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v1),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Papers.arxiv_2310_07224.Formulations

/-!
# Moreau Decomposition, Support Function, and Dual-Cone Projection for Top-$k$-Sum Projection

Moreau–Yosida proximal decomposition, closed-form Fenchel conjugate, and dual-cone projection
characterization for the top-$k$-sum sublevel set from Section 2.1 of Jake Roth and Ying Cui,
*On $O(n)$ Algorithms for Projection onto the Top-$k$-sum Constraint* (`arXiv:2310.07224v1`):

1. **Proximal indicator and Moreau decomposition**: identification of `TauCeti.proximalMap` of
   `MonotoneOperator.indicatorEReal (topKSumBall n k r)` at unit step size with `projTopKSumBall`,
   and Moreau's primal-dual decomposition.
2. **Closed-form Legendre–Fenchel conjugate (support function)**: exact evaluation of the conjugate
   of `MonotoneOperator.indicatorEReal (topKSumBall n k r)`, equivalence with
   `(B(c)⁻¹)ᵀ c ≥ 0` when `(κ, p)` is a top-$k$ pivot pair of `c`, exact conjugate of the fixed
   unsorted polyhedron `unsortedFeasibleSet κ p r`, and a concrete `Fin 2` witness separating
   fixed-$B(x₀)$ nonnegativity from finiteness of the conjugate.
3. **Dual-cone projection and KKT LCP at `x₀`**: exact characterization of the dual proximal vector
   `x₀ - projTopKSumBall hk hkn r x₀` as the Euclidean projection of `x₀ - (r / k) • onesVec n` onto
   `{w | 0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ w.ofLp}` and via its KKT linear complementarity problem for
   any top-$k$ pivot pair `(κ, p)` of `x₀`.

## Main declarations

- `proximalMap_indicator_topKSumBall`, `moreau_decomposition_topKSumBall`,
  `proximalMap_fenchelConjugate_indicator_topKSumBall`.
- `fenchelConjugate_indicator_topKSumBall`, `nonneg_inv_transpose_unsortedMatrix_mulVec_iff`,
  `fenchelConjugate_indicator_topKSumBall_of_isTopKPivotPair`,
  `fenchelConjugate_indicator_unsortedFeasibleSet`,
  `exists_fixed_unsortedMatrix_conjugate_discrepancy`, `isMinOn_unsortedDualCone_iff`,
  `isLCPSolution_unsortedDualCone_iff`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v1`):

- Section 2.1, Moreau decomposition and support function (`\label{lem:conjugate_unsorted}` and
  dual projection / KKT LCP formulation on lines 564–566): `proximalMap_indicator_topKSumBall`,
  `moreau_decomposition_topKSumBall`, `proximalMap_fenchelConjugate_indicator_topKSumBall`,
  `fenchelConjugate_indicator_topKSumBall`, `nonneg_inv_transpose_unsortedMatrix_mulVec_iff`,
  `fenchelConjugate_indicator_topKSumBall_of_isTopKPivotPair`,
  `fenchelConjugate_indicator_unsortedFeasibleSet`,
  `exists_fixed_unsortedMatrix_conjugate_discrepancy`, `isMinOn_unsortedDualCone_iff`,
  `isLCPSolution_unsortedDualCone_iff`.

## Formalization Notes

- Statement and proof discrepancies in `\label{lem:conjugate_unsorted}`
  (`topksum.tex`, lines 521–560):
  1. Line 521 states the conjugate formula for arbitrary $c \in \mathbb{R}^n$ using the matrix $B$
     from `\label{eq:maxksum_projection_unsorted}` (built from $x^0$), and line 531 equates
     $\max_x \{c^\top x : x \in \mathcal{B}^r_{(k)}\}$ with $\max_x \{c^\top x : B x \le b\}$.
     Because $\{x : B(x^0) x \le b\}$ is a strict subset of $\mathcal{B}^r_{(k)}$, fixing $B(x^0)$
     makes the polyhedral conjugate finite on a strictly larger cone than the support function of
     $\mathcal{B}^r_{(k)}$ (`exists_fixed_unsortedMatrix_conjugate_discrepancy`). As the second
     half of the proof (lines 539–540) indicates, $B = B(c)$ must be constructed from a top-$k$
     index-pivot pair of $c$ itself (`nonneg_inv_transpose_unsortedMatrix_mulVec_iff`).
     Nevertheless, at the specific primal input $x^0$, the fixed matrix $B(x^0)$ still yields the
     exact dual proximal vector $\tilde{y} = x^0 - \mathrm{proj}_{\mathcal{B}^r_{(k)}}(x^0)$ via
     projection onto $\{y : B(x^0)^{-\top} y \ge 0\}$ (`isMinOn_unsortedDualCone_iff`).
  2. In the explicit columns of $B^{-1}$ (lines 552–555), the basis-vector multiplier $(k+1)/k$
     should be $1$ so that $\mathbf{1}_\kappa^\top (\frac{1}{k}\mathbf{1}_n - e_q) = 0$ for
     $q \in \kappa \setminus \{[k]\}$ (`unsortedMatrix_mul_unsortedMatrixInv`), and line 560 writes
     $B^{-\top} c \le 0$ as a typographical slip for $B^{-\top} c \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2310_07224

open Finset Matrix
open scoped NNReal

section MoreauAndConjugate

variable {n k : ℕ}

private lemma isProper_indicatorEReal {H : Type*} {C : Set H} (hne : C.Nonempty) :
    TauCeti.IsProper (MonotoneOperator.indicatorEReal C) := by
  rcases hne with ⟨x₀, hx₀⟩; rw [TauCeti.isProper_iff]
  exact ⟨fun x ↦ by by_cases hx : x ∈ C <;> simp [hx], ⟨x₀, by simp [hx₀]⟩⟩

private lemma convex_epigraph_indicatorEReal {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {C : Set H} (hC : Convex ℝ C) :
    Convex ℝ {p : H × ℝ | MonotoneOperator.indicatorEReal C p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hx₁ : p₁.1 ∈ C := by by_contra h; simp [h] at hp₁
  have hx₂ : p₂.1 ∈ C := by by_contra h; simp [h] at hp₂
  simp only [hx₁, MonotoneOperator.indicatorEReal_of_mem] at hp₁
  simp only [hx₂, MonotoneOperator.indicatorEReal_of_mem] at hp₂
  have hx : a • p₁.1 + b • p₂.1 ∈ C := hC hx₁ hx₂ ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hx,
    MonotoneOperator.indicatorEReal_of_mem]
  exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.mp hp₁))
    (mul_nonneg hb (EReal.coe_nonneg.mp hp₂)))

private lemma lowerSemicontinuous_indicatorEReal {H : Type*} [TopologicalSpace H]
    {C : Set H} (hcl : IsClosed C) :
    LowerSemicontinuous (MonotoneOperator.indicatorEReal C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact (show MonotoneOperator.indicatorEReal C ⁻¹' Set.Iic ⊤ = Set.univ by ext; simp) ▸
      isClosed_univ
  · rcases lt_or_ge y 0 with hy_neg | hy_nn
    · have heq : MonotoneOperator.indicatorEReal C ⁻¹' Set.Iic y = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        intro hle; by_cases hx : x ∈ C
        · simp only [hx, MonotoneOperator.indicatorEReal_of_mem] at hle
          exact not_lt_of_ge hle hy_neg
        · rw [MonotoneOperator.indicatorEReal_of_notMem hx] at hle; exact hy_top (top_le_iff.mp hle)
      exact heq ▸ isClosed_empty
    · have heq : MonotoneOperator.indicatorEReal C ⁻¹' Set.Iic y = C := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic]
        by_cases hx : x ∈ C
        · simp [hx, hy_nn]
        · exact ⟨fun h ↦ False.elim (hy_top (top_le_iff.mp (by simpa [hx] using h))),
            fun h ↦ False.elim (hx h)⟩
      rw [heq]; exact hcl

/-- Proximal identification: at step `τ = 1`, `TauCeti.proximalMap` of the extended-real indicator
of `topKSumBall n k r` equals `projTopKSumBall hk hkn r`. -/
theorem proximalMap_indicator_topKSumBall (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (MonotoneOperator.indicatorEReal (topKSumBall n k r)) 1 x₀ =
      projTopKSumBall hk hkn r x₀ := by
  let φ := MonotoneOperator.indicatorEReal (topKSumBall n k r)
  have hφ := isProper_indicatorEReal (nonempty_topKSumBall hk hkn r)
  have hconv := convex_epigraph_indicatorEReal (convex_topKSumBall n k r)
  have hlsc := lowerSemicontinuous_indicatorEReal (isClosed_topKSumBall n k r)
  have hφp : φ (projTopKSumBall hk hkn r x₀) = ((0 : ℝ) : EReal) := by
    simp [φ, projTopKSumBall_mem hk hkn r x₀]
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv zero_lt_one,
    TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ _) hφp]
  intro y; by_cases hy : y ∈ topKSumBall n k r
  · simp only [φ, hy, MonotoneOperator.indicatorEReal_of_mem, sub_zero, innerₗ_apply_apply,
      NNReal.coe_one, inv_one, one_smul, EReal.coe_le_coe_iff]
    have hvi := inner_projTopKSumBall_le_zero hk hkn r x₀ hy
    rw [real_inner_comm, inner_sub_left] at hvi; linarith
  · simp [φ, hy]

/-- Moreau's primal-dual decomposition for `topKSumBall n k r` at unit step size. -/
theorem moreau_decomposition_topKSumBall (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ = projTopKSumBall hk hkn r x₀ +
      TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (MonotoneOperator.indicatorEReal (topKSumBall n k r))) 1 x₀ := by
  have h := TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one
    (isProper_indicatorEReal (nonempty_topKSumBall hk hkn r))
    (convex_epigraph_indicatorEReal (convex_topKSumBall n k r))
    (lowerSemicontinuous_indicatorEReal (isClosed_topKSumBall n k r)) x₀
  rw [proximalMap_indicator_topKSumBall hk hkn r x₀] at h; exact h.symm

/-- Dual proximal operator of `MonotoneOperator.indicatorEReal (topKSumBall n k r)` at step `1`. -/
theorem proximalMap_fenchelConjugate_indicator_topKSumBall (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (MonotoneOperator.indicatorEReal (topKSumBall n k r))) 1 x₀ =
      x₀ - projTopKSumBall hk hkn r x₀ :=
  eq_sub_of_add_eq' (moreau_decomposition_topKSumBall hk hkn r x₀).symm

private lemma fenchelConjugate_indicatorEReal_eq_coe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {x₀ c : H} {v : ℝ} (hx₀ : x₀ ∈ S)
    (hub : ∀ x ∈ S, inner ℝ x c ≤ v) (hatt : inner ℝ x₀ c = v) :
    TauCeti.fenchelConjugate (innerₗ H) (MonotoneOperator.indicatorEReal S) c = (v : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_
  · by_cases hx : x ∈ S
    · simp only [hx, MonotoneOperator.indicatorEReal_of_mem, sub_zero, innerₗ_apply_apply,
        EReal.coe_le_coe_iff]; exact hub x hx
    · simp [hx]
  · simpa [hx₀, innerₗ_apply_apply, hatt] using
      TauCeti.sub_le_fenchelConjugate (innerₗ H) (MonotoneOperator.indicatorEReal S) x₀ c

private lemma fenchelConjugate_indicatorEReal_eq_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {c : H} (hunbdd : ∀ M : ℝ, ∃ x ∈ S, M < inner ℝ x c) :
    TauCeti.fenchelConjugate (innerₗ H) (MonotoneOperator.indicatorEReal S) c = ⊤ := by
  by_contra hne_top
  obtain ⟨x₀, hx₀, -⟩ := hunbdd 0
  have hne_bot : TauCeti.fenchelConjugate (innerₗ H) (MonotoneOperator.indicatorEReal S) c ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ H)
      (by rw [MonotoneOperator.indicatorEReal_of_mem hx₀]; exact EReal.zero_ne_top) c
  set M := (TauCeti.fenchelConjugate (innerₗ H) (MonotoneOperator.indicatorEReal S) c).toReal
  obtain ⟨x, hx, hMx⟩ := hunbdd M
  have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H) (MonotoneOperator.indicatorEReal S) x c
  rw [MonotoneOperator.indicatorEReal_of_mem hx, sub_zero, innerₗ_apply_apply,
    ← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  linarith

/-- Closed-form Legendre–Fenchel conjugate (support function) of `topKSumBall n k r` for `1 ≤ k`
and `k ≤ n`: equal to `(r / k) * ∑ i, c_i` on `{c | 0 ≤ c ∧ ∀ i, c_i ≤ (1 / k) * ∑ j, c_j}` and
`⊤` elsewhere. -/
theorem fenchelConjugate_indicator_topKSumBall (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (MonotoneOperator.indicatorEReal (topKSumBall n k r)) c =
      @ite EReal ((∀ i : Fin n, 0 ≤ c.ofLp i) ∧
          ∀ i : Fin n, c.ofLp i ≤ (1 / (k : ℝ)) * ∑ j : Fin n, c.ofLp j)
        (Classical.propDecidable _)
        (((r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i : ℝ) : EReal) ⊤ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set S := ∑ j : Fin n, c.ofLp j
  by_cases hcond : (∀ i : Fin n, 0 ≤ c.ofLp i) ∧ ∀ i : Fin n, c.ofLp i ≤ (1 / (k : ℝ)) * S
  · rw [ite_eq_left hcond]
    let xstar : EuclideanSpace ℝ (Fin n) := (r / (k : ℝ)) • onesVec n
    have hxstar : xstar ∈ topKSumBall n k r := by
      rw [mem_topKSumBall_iff, show xstar = 0 + (r / (k : ℝ)) • onesVec n by simp [xstar],
        topKSum_add_smul_onesVec hkn, topKSum_zero_right, zero_add, mul_div_cancel₀ r hk_ne]
    refine fenchelConjugate_indicatorEReal_eq_coe hxstar (fun x hx ↦ ?_)
      (by rw [real_inner_smul_left, inner_onesVec_left])
    have hS_nn : 0 ≤ S := sum_nonneg fun i _ ↦ hcond.1 i
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · have hc_eq : c = 0 := by
        ext i; exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ hcond.1 j).mp hS0.symm i (mem_univ i)
      rw [hc_eq, inner_zero_right, ← hS0, mul_zero]
    · let w : EuclideanSpace ℝ (Fin n) := ((k : ℝ) / S) • c
      have hw : w ∈ phiSet n k := by
        rw [mem_phiSet_iff]
        refine ⟨fun i ↦ ⟨mul_nonneg (div_nonneg hk_pos.le hS_pos.le) (hcond.1 i), ?_⟩, ?_⟩
        · simp only [w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          calc ((k : ℝ) / S) * c.ofLp i ≤ ((k : ℝ) / S) * ((1 / (k : ℝ)) * S) :=
                mul_le_mul_of_nonneg_left (hcond.2 i) (div_nonneg hk_pos.le hS_pos.le)
            _ = 1 := by field_simp
        · simp only [w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
          exact div_mul_cancel₀ (k : ℝ) hS_pos.ne'
      have hwx := inner_le_topKSum_of_mem_phiSet hw x
      rw [real_inner_smul_left] at hwx
      have hmul := mul_le_mul_of_nonneg_left (hwx.trans (mem_topKSumBall_iff.mp hx))
        (div_nonneg hS_pos.le hk_pos.le)
      calc inner ℝ x c = inner ℝ c x := real_inner_comm c x
        _ = (S / (k : ℝ)) * (((k : ℝ) / S) * inner ℝ c x) := by field_simp
        _ ≤ (S / (k : ℝ)) * r := hmul
        _ = (r / (k : ℝ)) * S := by ring
  · rw [ite_eq_right hcond]
    refine fenchelConjugate_indicatorEReal_eq_top fun M ↦ ?_
    by_cases hnn : ∀ i : Fin n, 0 ≤ c.ofLp i
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (1 / (k : ℝ)) * S < c.ofLp i₀ := by
        by_contra hall; push Not at hall; exact hcond ⟨hnn, hall⟩
      set δ := c.ofLp i₀ - (1 / (k : ℝ)) * S
      have hδ : 0 < δ := sub_pos.mpr hi₀
      let t : ℝ := max 0 ((M + 1 - (r / (k : ℝ)) * S) / δ)
      let x : EuclideanSpace ℝ (Fin n) :=
        (r / (k : ℝ)) • onesVec n + t • (EuclideanSpace.single i₀ 1 - (1 / (k : ℝ)) • onesVec n)
      refine ⟨x, ?_, ?_⟩
      · rw [mem_topKSumBall_iff]; let θ : ℝ := r / (k : ℝ) - t / (k : ℝ)
        have hub := topKSum_le_mul_add_sum_max hkn x θ
        have hsum_max : ∑ i : Fin n, max (x.ofLp i - θ) 0 = t := by
          rw [sum_eq_single i₀]
          · rw [show x.ofLp i₀ - θ = t by simp [x, θ]; ring, max_eq_left (le_max_left _ _)]
          · intro j _ hji₀; rw [show x.ofLp j - θ = 0 by simp [x, θ, hji₀]; ring, max_self]
          · intro hi₀_not; exact absurd (mem_univ i₀) hi₀_not
        have hθk : (k : ℝ) * θ + t = r := by simp only [θ]; field_simp; ring
        linarith
      · have hinner : inner ℝ x c = (r / (k : ℝ)) * S + t * δ := by
          simp only [x, δ, inner_add_left, inner_sub_left, real_inner_smul_left,
            inner_onesVec_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
          change (r / (k : ℝ)) * S + t * (c.ofLp i₀ - 1 / (k : ℝ) * S) =
            (r / (k : ℝ)) * S + t * (c.ofLp i₀ - 1 / (k : ℝ) * S); rfl
        linarith [(div_le_iff₀ hδ).mp (le_max_right (0 : ℝ) ((M + 1 - (r / (k : ℝ)) * S) / δ))]
    · push Not at hnn; obtain ⟨i₀, hi₀⟩ := hnn; set δ := -c.ofLp i₀
      have hδ : 0 < δ := neg_pos.mpr hi₀
      let t : ℝ := max 0 ((M + 1 - (r / (k : ℝ)) * S) / δ)
      let x : EuclideanSpace ℝ (Fin n) := (r / (k : ℝ)) • onesVec n - t • EuclideanSpace.single i₀ 1
      refine ⟨x, ?_, ?_⟩
      · rw [mem_topKSumBall_iff]
        have hle_coord : ∀ i : Fin n, x.ofLp i ≤ ((r / (k : ℝ)) • onesVec n).ofLp i := fun i ↦ by
          simp only [x, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
          split_ifs <;> linarith [le_max_left (0 : ℝ) ((M + 1 - (r / (k : ℝ)) * S) / δ)]
        have hr_eq : topKSum k ((r / (k : ℝ)) • onesVec n) = r := by
          rw [show ((r / (k : ℝ)) • onesVec n) = 0 + (r / (k : ℝ)) • onesVec n by simp,
            topKSum_add_smul_onesVec hkn, topKSum_zero_right, zero_add, mul_div_cancel₀ r hk_ne]
        exact (topKSum_mono k hle_coord).trans_eq hr_eq
      · have hinner : inner ℝ x c = (r / (k : ℝ)) * S + t * δ := by
          simp only [x, δ, inner_sub_left, real_inner_smul_left, inner_onesVec_left,
            EuclideanSpace.inner_single_left, conj_trivial, one_mul]
          change (r / (k : ℝ)) * S - t * c.ofLp i₀ = (r / (k : ℝ)) * S + t * -c.ofLp i₀; ring
        linarith [(div_le_iff₀ hδ).mp (le_max_right (0 : ℝ) ((M + 1 - (r / (k : ℝ)) * S) / δ))]

private lemma unsortedMatrixInv_transpose_mulVec_apply (κ : Finset (Fin n)) (p : Fin n)
    (v : Fin n → ℝ) (i : Fin n) :
    ((unsortedMatrixInv κ p)ᵀ *ᵥ v) i =
      if h : i.1 = 0 then (1 / (κ.card : ℝ)) * ∑ j : Fin n, v j
      else
        let q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
        if q ∈ κ then (1 / (κ.card : ℝ)) * (∑ j : Fin n, v j) - v q else v q := by
  simp only [mulVec, dotProduct, transpose_apply, unsortedMatrixInv_apply]
  by_cases hi : i.1 = 0
  · simp [hi, mul_sum]
  · simp only [hi, ↓reduceDIte]; set q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
    split_ifs <;> simp [sub_mul, ← mul_sum]

private lemma inner_eq_dotProduct_ofLp_aux (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = y.ofLp ⬝ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

/-- Dual-cone characterization via `B(c)⁻¹ᵀ`: when `(κ, p)` is a valid top-$k$ index-pivot pair of
`c` itself (`1 ≤ k`, `k ≤ n`), nonnegativity of `(unsortedMatrix κ p)⁻¹ᵀ *ᵥ c.ofLp` is equivalent
to `0 ≤ c` and `c_i ≤ (1 / k) * ∑ j, c_j` for every `i`. -/
theorem nonneg_inv_transpose_unsortedMatrix_mulVec_iff (hk : 1 ≤ k) (hkn : k ≤ n)
    {c : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k c κ p) :
    0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ c.ofLp ↔
      (∀ i : Fin n, 0 ≤ c.ofLp i) ∧
        ∀ i : Fin n, c.ofLp i ≤ (1 / (k : ℝ)) * ∑ j : Fin n, c.ofLp j := by
  rcases hκp with ⟨hcard, hp_mem, hge, hle⟩
  rw [inv_unsortedMatrix hp_mem]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set S := ∑ j : Fin n, c.ofLp j
  constructor
  · intro hnn
    have h0 := hnn ⟨0, p.pos⟩
    rw [Pi.zero_apply, unsortedMatrixInv_transpose_mulVec_apply, dite_eq_left rfl, hcard] at h0
    have hS_nn : 0 ≤ S := nonneg_of_mul_nonneg_right h0 (one_div_pos.mpr hk_pos)
    have hrow_q : ∀ q : Fin n, q ≠ p →
        (q ∈ κ → c.ofLp q ≤ (1 / (k : ℝ)) * S) ∧ (q ∉ κ → 0 ≤ c.ofLp q) := fun q hqp ↦ by
      obtain ⟨m, hm⟩ := exists_nonPivotIdx_eq hqp
      set row : Fin n := ⟨m.1 + 1, by omega⟩
      have hrow_ne : row.1 ≠ 0 := by simp [row]
      have hrow := hnn row
      rw [Pi.zero_apply, unsortedMatrixInv_transpose_mulVec_apply, dite_eq_right hrow_ne] at hrow
      have hidx : (⟨row.1 - 1, by omega⟩ : Fin (n - 1)) = m := by ext; simp [row]
      simp only [hidx, hm, hcard] at hrow
      exact ⟨fun hq ↦ by simp only [hq, ↓reduceIte] at hrow; linarith,
        fun hq ↦ by simp only [hq, ↓reduceIte] at hrow; exact hrow⟩
    rcases lt_or_eq_of_le hkn with hkn_lt | rfl
    · obtain ⟨q₀, hq₀_sdiff⟩ := (card_pos.mp
        (by rw [card_sdiff_of_subset (subset_univ κ), card_fin, hcard]; omega) :
        (univ \ κ).Nonempty)
      have hq₀_not : q₀ ∉ κ := (mem_sdiff.mp hq₀_sdiff).2
      have hcp_nn : 0 ≤ c.ofLp p :=
        ((hrow_q q₀ (fun h ↦ hq₀_not (h ▸ hp_mem))).2 hq₀_not).trans (hle q₀ hq₀_not)
      have hall_nn : ∀ i : Fin n, 0 ≤ c.ofLp i := fun i ↦ by
        by_cases hi : i ∈ κ <;> [exact hcp_nn.trans (hge i hi);
          exact (hrow_q i (fun h ↦ hi (h ▸ hp_mem))).2 hi]
      have hcp_le : c.ofLp p ≤ (1 / (k : ℝ)) * S := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · simpa using single_le_sum (fun j _ ↦ hall_nn j) (mem_univ p)
        · obtain ⟨q₁, hq₁⟩ := (card_pos.mp (by rw [card_erase_of_mem hp_mem, hcard]; omega) :
            (κ.erase p).Nonempty)
          exact (hge q₁ (mem_erase.mp hq₁).2).trans
            ((hrow_q q₁ (mem_erase.mp hq₁).1).1 (mem_erase.mp hq₁).2)
      refine ⟨hall_nn, fun i ↦ ?_⟩
      by_cases hi : i ∈ κ
      · rcases eq_or_ne i p with rfl | hip <;> [exact hcp_le; exact (hrow_q i hip).1 hi]
      · exact (hle i hi).trans hcp_le
    · have hκ_univ : κ = univ := eq_univ_of_card κ (hcard.trans (card_fin k).symm)
      have hq_le : ∀ q : Fin k, q ≠ p → c.ofLp q ≤ (1 / (k : ℝ)) * S := fun q hqp ↦
        (hrow_q q hqp).1 (hκ_univ ▸ mem_univ q)
      have hsum_erase : ∑ q ∈ univ.erase p, c.ofLp q ≤ ((k - 1 : ℝ) / (k : ℝ)) * S := by
        calc ∑ q ∈ univ.erase p, c.ofLp q ≤ ∑ _q ∈ univ.erase p, (1 / (k : ℝ)) * S :=
              sum_le_sum fun q hq ↦ hq_le q (mem_erase.mp hq).1
          _ = ((k - 1 : ℝ) / (k : ℝ)) * S := by
              rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ p), card_fin,
                Nat.cast_sub hk]; ring
      have hadd_erase := add_sum_erase univ c.ofLp (mem_univ p)
      have h1 : S - ((k - 1 : ℝ) / (k : ℝ)) * S = (1 / (k : ℝ)) * S := by
        field_simp [hk_pos.ne']; ring
      have hcp_ge : (1 / (k : ℝ)) * S ≤ c.ofLp p := by linarith
      have hall_nn : ∀ i : Fin k, 0 ≤ c.ofLp i := fun i ↦
        ((mul_nonneg (by positivity) hS_nn).trans hcp_ge).trans (hge i (hκ_univ ▸ mem_univ i))
      have hcp_le : c.ofLp p ≤ (1 / (k : ℝ)) * S := by
        rcases eq_or_lt_of_le hk with h1' | hk2
        · subst h1'; have hp_eq : p = 0 := Subsingleton.elim p 0
          have hS_eq : S = c.ofLp p := by simp [S, hp_eq]
          simp [S, hS_eq]
        · obtain ⟨q₁, hq₁⟩ := (card_pos.mp
            (by rw [card_erase_of_mem (mem_univ p), card_fin]; omega) :
            ((univ : Finset (Fin k)).erase p).Nonempty)
          exact (hge q₁ (hκ_univ ▸ mem_univ q₁)).trans (hq_le q₁ (mem_erase.mp hq₁).1)
      refine ⟨hall_nn, fun i ↦ ?_⟩
      rcases eq_or_ne i p with rfl | hip <;> [exact hcp_le; exact hq_le i hip]
  · rintro ⟨hnn, hub⟩ i
    rw [Pi.zero_apply, unsortedMatrixInv_transpose_mulVec_apply, hcard]
    by_cases hi : i.1 = 0
    · rw [dite_eq_left hi]; exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ hnn j)
    · rw [dite_eq_right hi]; dsimp only
      set q := nonPivotIdx p ⟨i.1 - 1, by omega⟩
      split_ifs <;> [linarith [hub q]; exact hnn q]

/-- Conjugate of `topKSumBall n k r` expressed via `0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ c.ofLp` when
`IsTopKPivotPair k c κ p` holds (`B = B(c)`). -/
theorem fenchelConjugate_indicator_topKSumBall_of_isTopKPivotPair (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : ℝ) {c : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k c κ p) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (MonotoneOperator.indicatorEReal (topKSumBall n k r)) c =
      @ite EReal (0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ c.ofLp) (Classical.propDecidable _)
        (((r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i : ℝ) : EReal) ⊤ := by
  rw [fenchelConjugate_indicator_topKSumBall hk hkn r c]
  have hiff := nonneg_inv_transpose_unsortedMatrix_mulVec_iff hk hkn hκp
  by_cases h : 0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ c.ofLp
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hiff.mpr hc))]

/-- Exact Legendre–Fenchel conjugate of the indicator of `unsortedFeasibleSet κ p r` for any fixed
`κ` and `p ∈ κ` with `κ.card = k`. -/
theorem fenchelConjugate_indicator_unsortedFeasibleSet {κ : Finset (Fin n)} {p : Fin n}
    (hcard : κ.card = k) (hp : p ∈ κ) (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (MonotoneOperator.indicatorEReal (unsortedFeasibleSet κ p r)) c =
      @ite EReal (0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ c.ofLp) (Classical.propDecidable _)
        (((r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i : ℝ) : EReal) ⊤ := by
  let B := unsortedMatrix κ p
  let Binv := unsortedMatrixInv κ p
  have hBinv : B⁻¹ = Binv := inv_unsortedMatrix hp
  have hBB : B * Binv = 1 := unsortedMatrix_mul_unsortedMatrixInv hp
  have hBB' : Binv * B = 1 := unsortedMatrixInv_mul_unsortedMatrix hp
  set dualVec := Binvᵀ *ᵥ c.ofLp
  have hinner_id : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ x c = dualVec ⬝ᵥ (B *ᵥ x.ofLp) := fun x ↦ by
    have hx_eq : Binv *ᵥ (B *ᵥ x.ofLp) = x.ofLp := by
      rw [Matrix.mulVec_mulVec, hBB', Matrix.one_mulVec]
    calc inner ℝ x c = c.ofLp ⬝ᵥ x.ofLp := inner_eq_dotProduct_ofLp_aux x c
      _ = c.ofLp ⬝ᵥ (Binv *ᵥ (B *ᵥ x.ofLp)) := by rw [hx_eq]
      _ = dualVec ⬝ᵥ (B *ᵥ x.ofLp) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hrhs_dot : dualVec ⬝ᵥ unsortedRhs n r = (r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i := by
    let i₀ : Fin n := ⟨0, p.pos⟩
    rw [dotProduct, sum_eq_single i₀]
    · simp [dualVec, Binv, unsortedMatrixInv_transpose_mulVec_apply, i₀, hcard]; ring
    · intro j _ hji₀; rw [unsortedRhs_apply, ite_eq_right (fun h ↦ hji₀ (Fin.ext h)), mul_zero]
    · intro hnot; exact absurd (mem_univ i₀) hnot
  by_cases hnn : 0 ≤ B⁻¹ᵀ *ᵥ c.ofLp
  · rw [ite_eq_left hnn]; rw [hBinv] at hnn
    let xstar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Binv *ᵥ unsortedRhs n r)
    have hBxstar : B *ᵥ xstar.ofLp = unsortedRhs n r := by
      simp only [xstar, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
    refine fenchelConjugate_indicatorEReal_eq_coe
      (mem_unsortedFeasibleSet_iff_mulVec_le.mpr (by rw [hBxstar]))
      (fun x hx ↦ by
        rw [hinner_id x, ← hrhs_dot]
        exact sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (mem_unsortedFeasibleSet_iff_mulVec_le.mp hx i) (hnn i))
      (by rw [hinner_id xstar, hBxstar, hrhs_dot])
  · rw [ite_eq_right hnn]; rw [hBinv] at hnn
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, dualVec i₀ < 0 := by
      by_contra hall; push Not at hall; exact hnn hall
    refine fenchelConjugate_indicatorEReal_eq_top fun M ↦ ?_
    set δ := -dualVec i₀; have hδ : 0 < δ := neg_pos.mpr hi₀
    let t : ℝ := max 0 ((M + 1 - (r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i) / δ)
    let y : Fin n → ℝ := unsortedRhs n r - t • Pi.single i₀ 1
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Binv *ᵥ y)
    have hBx : B *ᵥ x.ofLp = y := by simp only [x, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
    refine ⟨x, mem_unsortedFeasibleSet_iff_mulVec_le.mpr fun j ↦ ?_, ?_⟩
    · rw [hBx]; simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hsingle : (0 : ℝ) ≤ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j := by
        rcases eq_or_ne j i₀ with rfl | hne <;> simp [*]
      nlinarith [le_max_left (0 : ℝ) ((M + 1 - (r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i) / δ)]
    · rw [hinner_id x, hBx]
      have hdot_y : dualVec ⬝ᵥ y = (r / (k : ℝ)) * (∑ i : Fin n, c.ofLp i) + t * δ := by
        simp [y, dotProduct_sub, dotProduct_smul, hrhs_dot, δ]; ring
      linarith [(div_le_iff₀ hδ).mp
        (le_max_right (0 : ℝ) ((M + 1 - (r / (k : ℝ)) * ∑ i : Fin n, c.ofLp i) / δ))]

/-- Concrete `Fin 2` counterexample (`n = 2, k = 1, r = 0, x₀ = (2, 0), c = (-1, 2)`) showing that
evaluating `0 ≤ (B(x₀)⁻¹)ᵀ c` with `B(x₀)` fixed rather than `B(c)` does not characterize
finiteness of the conjugate of `topKSumBall`: `(κ, p) = ({0}, 0)` is the unique top-$1$
index-pivot pair of `x₀` and `0 ≤ (B(x₀)⁻¹)ᵀ c`, yet the conjugate of `topKSumBall 2 1 0` at `c`
is `⊤`. -/
theorem exists_fixed_unsortedMatrix_conjugate_discrepancy :
    ∃ (x₀ c : EuclideanSpace ℝ (Fin 2)),
      0 < topKSum 1 x₀ ∧
        (∀ (κ : Finset (Fin 2)) (p : Fin 2), IsTopKPivotPair 1 x₀ κ p ↔ κ = {0} ∧ p = 0) ∧
        0 ≤ (unsortedMatrix ({0} : Finset (Fin 2)) 0)⁻¹ᵀ *ᵥ c.ofLp ∧
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (MonotoneOperator.indicatorEReal (topKSumBall 2 1 0)) c = ⊤ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
  have hx₀_pos : 0 < topKSum 1 x₀ := by
    have hle : (2 : ℝ) ≤ topKSum 1 x₀ := by simpa [x₀] using le_topKSum_one x₀ 0
    linarith
  refine ⟨x₀, c, hx₀_pos, ?_, ?_, ?_⟩
  · intro κ p; rw [isTopKPivotPair_iff]
    constructor
    · rintro ⟨hcard, hp_mem, _, hle⟩; obtain ⟨q, rfl⟩ := card_eq_one.mp hcard
      rw [mem_singleton.mp hp_mem] at hle ⊢; fin_cases q
      · exact ⟨rfl, rfl⟩
      · exfalso; have hbad := hle 0 (by decide); norm_num [x₀] at hbad
    · rintro ⟨rfl, rfl⟩; refine ⟨by decide, by decide, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases i <;> [norm_num [x₀]; simp at hi]
      · fin_cases j <;> [simp at hj; norm_num [x₀]]
  · rw [inv_unsortedMatrix (by decide)]; intro i
    rw [unsortedMatrixInv_transpose_mulVec_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num [c, Fin.succAbove]
  · rw [fenchelConjugate_indicator_topKSumBall (le_refl 1) (by decide) 0 c]
    have hnot : ¬ ((∀ i : Fin 2, 0 ≤ c.ofLp i) ∧
        ∀ i : Fin 2, c.ofLp i ≤ (1 / (1 : ℝ)) * ∑ j : Fin 2, c.ofLp j) := by
      rintro ⟨hnn, -⟩; have h0 := hnn 0; norm_num [c] at h0
    rw [ite_eq_right (by simpa using hnot)]

private lemma unsortedDualCone_mem_and_vi (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) :
    let ytilde := x₀ - projTopKSumBall hk hkn r x₀
    let z₀ := x₀ - (r / (k : ℝ)) • onesVec n
    0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ ytilde.ofLp ∧
      ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ w.ofLp →
        inner ℝ (z₀ - ytilde) (w - ytilde) ≤ 0 := by
  let B := unsortedMatrix κ p
  let Binv := unsortedMatrixInv κ p
  have hp_mem : p ∈ κ := hκp.2.1
  have hBinv : B⁻¹ = Binv := inv_unsortedMatrix hp_mem
  have hBB : B * Binv = 1 := unsortedMatrix_mul_unsortedMatrixInv hp_mem
  have hBB' : Binv * B = 1 := unsortedMatrixInv_mul_unsortedMatrix hp_mem
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  set xtilde := projTopKSumBall hk hkn r x₀
  set ytilde := x₀ - xtilde
  set z₀ := x₀ - (r / (k : ℝ)) • onesVec n
  have hxtilde_uns : B *ᵥ xtilde.ofLp ≤ unsortedRhs n r :=
    mem_unsortedFeasibleSet_iff_mulVec_le.mp (projTopKSumBall_mem_unsortedFeasibleSet hk hkn r hκp)
  refine ⟨fun i ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Pi.zero_apply, hBinv]
    let v : Fin n → ℝ := Binv *ᵥ Pi.single i 1
    have hBv : B *ᵥ v = Pi.single i 1 := by
      simp only [v, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
    let x' : EuclideanSpace ℝ (Fin n) := xtilde - WithLp.toLp 2 v
    have hx'_uns : x' ∈ unsortedFeasibleSet κ p r := by
      rw [mem_unsortedFeasibleSet_iff_mulVec_le]; intro j
      simp only [x', WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
      rw [WithLp.ofLp_toLp, hBv]
      have hsingle : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
        rcases eq_or_ne j i with rfl | hne <;> simp [*]
      linarith [hxtilde_uns j]
    have hvi := inner_projTopKSumBall_le_zero hk hkn r x₀
      (unsortedFeasibleSet_subset_topKSumBall hκp.1 p r hx'_uns)
    have hrew : inner ℝ (x₀ - xtilde) (x' - xtilde) = -((Binvᵀ *ᵥ ytilde.ofLp) i) := by
      have hsub : (x' - xtilde).ofLp = -v := by ext j; simp [x']
      calc inner ℝ ytilde (x' - xtilde) = (x' - xtilde).ofLp ⬝ᵥ ytilde.ofLp :=
            inner_eq_dotProduct_ofLp_aux ytilde (x' - xtilde)
        _ = -v ⬝ᵥ ytilde.ofLp := by rw [hsub]
        _ = -(ytilde.ofLp ⬝ᵥ v) := by rw [neg_dotProduct, dotProduct_comm]
        _ = -((Binvᵀ *ᵥ ytilde.ofLp) ⬝ᵥ Pi.single i 1) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = -((Binvᵀ *ᵥ ytilde.ofLp) i) := by simp
    linarith
  · rw [show z₀ - ytilde = xtilde - (r / (k : ℝ)) • onesVec n by simp only [z₀, ytilde]; abel,
      inner_sub_right]
    have hw_le : inner ℝ (xtilde - (r / (k : ℝ)) • onesVec n) w ≤ 0 := by
      have hw' : 0 ≤ Binvᵀ *ᵥ w.ofLp := by simpa [B, hBinv] using hw
      have h1 : inner ℝ xtilde w = (Binvᵀ *ᵥ w.ofLp) ⬝ᵥ (B *ᵥ xtilde.ofLp) := by
        have hxtilde_eq : Binv *ᵥ (B *ᵥ xtilde.ofLp) = xtilde.ofLp := by
          rw [Matrix.mulVec_mulVec, hBB', Matrix.one_mulVec]
        calc inner ℝ xtilde w = w.ofLp ⬝ᵥ xtilde.ofLp := inner_eq_dotProduct_ofLp_aux xtilde w
          _ = w.ofLp ⬝ᵥ (Binv *ᵥ (B *ᵥ xtilde.ofLp)) := by rw [hxtilde_eq]
          _ = (Binvᵀ *ᵥ w.ofLp) ⬝ᵥ (B *ᵥ xtilde.ofLp) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h2 : (Binvᵀ *ᵥ w.ofLp) ⬝ᵥ unsortedRhs n r =
          inner ℝ ((r / (k : ℝ)) • onesVec n) w := by
        let i₀ : Fin n := ⟨0, p.pos⟩
        rw [real_inner_smul_left, inner_onesVec_left, dotProduct, sum_eq_single i₀]
        · simp [Binv, unsortedMatrixInv_transpose_mulVec_apply, i₀, hκp.1]; ring
        · intro j _ hji₀; rw [unsortedRhs_apply, ite_eq_right (fun h ↦ hji₀ (Fin.ext h)), mul_zero]
        · intro hnot; exact absurd (mem_univ i₀) hnot
      have h3 : (Binvᵀ *ᵥ w.ofLp) ⬝ᵥ (B *ᵥ xtilde.ofLp) ≤
          (Binvᵀ *ᵥ w.ofLp) ⬝ᵥ unsortedRhs n r :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxtilde_uns j) (hw' j)
      rw [inner_sub_left, h1, ← h2]; linarith
    have hones_mem : (r / (k : ℝ)) • onesVec n ∈ topKSumBall n k r := by
      rw [mem_topKSumBall_iff,
        show ((r / (k : ℝ)) • onesVec n) = 0 + (r / (k : ℝ)) • onesVec n by simp,
        topKSum_add_smul_onesVec hkn, topKSum_zero_right, zero_add, mul_div_cancel₀ r hk_ne]
    have hvi_ones := inner_projTopKSumBall_le_zero hk hkn r x₀ hones_mem
    have hytilde_ge : 0 ≤ inner ℝ (xtilde - (r / (k : ℝ)) • onesVec n) ytilde := by
      rw [show (r / (k : ℝ)) • onesVec n - xtilde = -(xtilde - (r / (k : ℝ)) • onesVec n) by abel,
        inner_neg_right, real_inner_comm] at hvi_ones
      linarith
    linarith

/-- Dual-cone projection characterization at `x₀`: even with fixed `(κ, p)` satisfying
`IsTopKPivotPair k x₀ κ p`, `y` minimizes `‖y - (x₀ - (r / k) • onesVec n)‖` over
`{y | 0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ y.ofLp}` if and only if `y` equals the dual proximal point
`TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ _)
(indicatorEReal (topKSumBall n k r))) 1 x₀` (`= x₀ - projTopKSumBall hk hkn r x₀`). -/
theorem isMinOn_unsortedDualCone_iff (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) :
    (y ∈ {w : EuclideanSpace ℝ (Fin n) | 0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ w.ofLp} ∧
        IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - (x₀ - (r / (k : ℝ)) • onesVec n)‖)
          {w : EuclideanSpace ℝ (Fin n) | 0 ≤ (unsortedMatrix κ p)⁻¹ᵀ *ᵥ w.ofLp} y) ↔
      y = TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (MonotoneOperator.indicatorEReal (topKSumBall n k r))) 1 x₀ := by
  rw [proximalMap_fenchelConjugate_indicator_topKSumBall hk hkn r x₀]
  obtain ⟨hytilde_mem, hytilde_vi⟩ := unsortedDualCone_mem_and_vi hk hkn r hκp
  set ytilde := x₀ - projTopKSumBall hk hkn r x₀
  set z₀ := x₀ - (r / (k : ℝ)) • onesVec n
  rw [isMinOn_iff]
  refine ⟨fun ⟨hy_mem, hmin⟩ ↦ ?_, fun hyeq ↦ ?_⟩
  · have hle : ‖z₀ - y‖ ≤ ‖z₀ - ytilde‖ := by
      rw [norm_sub_rev z₀ y, norm_sub_rev z₀ ytilde]; exact hmin ytilde hytilde_mem
    have hvi := hytilde_vi y hy_mem
    have hsq_le : ‖z₀ - y‖ ^ 2 ≤ ‖z₀ - ytilde‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq : ‖z₀ - y‖ ^ 2 =
        ‖z₀ - ytilde‖ ^ 2 - 2 * inner ℝ (z₀ - ytilde) (y - ytilde) + ‖y - ytilde‖ ^ 2 := by
      rw [show z₀ - y = (z₀ - ytilde) - (y - ytilde) by abel, norm_sub_sq_real]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (y - ytilde)]) (norm_nonneg _)))
  · rw [hyeq]
    refine ⟨hytilde_mem, fun w hw ↦ ?_⟩
    have hvi := hytilde_vi w hw
    have h1 : ‖z₀ - w‖ ^ 2 =
        ‖z₀ - ytilde‖ ^ 2 - 2 * inner ℝ (z₀ - ytilde) (w - ytilde) + ‖w - ytilde‖ ^ 2 := by
      rw [show z₀ - w = (z₀ - ytilde) - (w - ytilde) by abel, norm_sub_sq_real]
    have hsq : ‖z₀ - ytilde‖ ^ 2 ≤ ‖z₀ - w‖ ^ 2 := by nlinarith [sq_nonneg ‖w - ytilde‖]
    rw [norm_sub_rev ytilde z₀, norm_sub_rev w z₀]
    nlinarith [norm_nonneg (z₀ - ytilde), norm_nonneg (z₀ - w)]

/-- KKT linear complementarity characterization of the Moreau dual-cone projection problem at `x₀`:
when `(κ, p)` is a valid top-$k$ index-pivot pair of `x₀` (`1 ≤ k`, `k ≤ n`), `z` solves
`LCP((unsortedMatrix κ p)⁻¹ᵀ * (unsortedMatrix κ p)⁻¹,
  (unsortedMatrix κ p)⁻¹ᵀ *ᵥ (x₀ - (r / k) • onesVec n).ofLp)` if and only if
`(x₀ - (r / k) • onesVec n).ofLp + (unsortedMatrix κ p)⁻¹ *ᵥ z =
  (x₀ - projTopKSumBall hk hkn r x₀).ofLp`. -/
theorem isLCPSolution_unsortedDualCone_iff (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {κ : Finset (Fin n)} {p : Fin n}
    (hκp : IsTopKPivotPair k x₀ κ p) (z : Fin n → ℝ) :
    Complementarity.IsLCPSolution
        ((unsortedMatrix κ p)⁻¹ᵀ * (unsortedMatrix κ p)⁻¹)
        ((unsortedMatrix κ p)⁻¹ᵀ *ᵥ (x₀ - (r / (k : ℝ)) • onesVec n).ofLp) z ↔
      (x₀ - (r / (k : ℝ)) • onesVec n).ofLp + (unsortedMatrix κ p)⁻¹ *ᵥ z =
        (x₀ - projTopKSumBall hk hkn r x₀).ofLp := by
  let B := unsortedMatrix κ p
  let A : Matrix (Fin n) (Fin n) ℝ := -B⁻¹ᵀ
  have hBinv : B * B⁻¹ = 1 := by
    rw [inv_unsortedMatrix hκp.2.1]; exact unsortedMatrix_mul_unsortedMatrixInv hκp.2.1
  have hA : IsUnit A := isUnit_iff_exists_inv.mpr ⟨-Bᵀ, by
    change (-B⁻¹ᵀ) * (-Bᵀ) = 1
    rw [neg_mul_neg, ← Matrix.transpose_mul, hBinv, Matrix.transpose_one]⟩
  obtain ⟨hmem, hvi⟩ := unsortedDualCone_mem_and_vi hk hkn r hκp
  have hiff := isLCPSolution_mul_transpose_iff_of_vi hA
    (b := 0) (s₀ := x₀ - (r / (k : ℝ)) • onesVec n) (xbar := x₀ - projTopKSumBall hk hkn r x₀)
    (fun i ↦ by
      have hi := hmem i
      simp only [A, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith)
    (fun w hw ↦ hvi w fun i ↦ by
      have hi := hw i
      simp only [A, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith) z
  have hM : A * Aᵀ = B⁻¹ᵀ * B⁻¹ := by
    simp only [A, Matrix.transpose_neg, Matrix.transpose_transpose, neg_mul_neg]
  have hq : (0 : Fin n → ℝ) - A *ᵥ (x₀ - (r / (k : ℝ)) • onesVec n).ofLp =
      B⁻¹ᵀ *ᵥ (x₀ - (r / (k : ℝ)) • onesVec n).ofLp := by
    ext i; simp [A, Matrix.neg_mulVec]
  have hsub : (x₀ - (r / (k : ℝ)) • onesVec n).ofLp - Aᵀ *ᵥ z =
      (x₀ - (r / (k : ℝ)) • onesVec n).ofLp + B⁻¹ *ᵥ z := by
    ext i; simp [A, Matrix.neg_mulVec]
  rwa [hM, hq, hsub] at hiff

end MoreauAndConjugate

end Papers.arxiv_2310_07224
