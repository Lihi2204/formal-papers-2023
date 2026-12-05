module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge R. Bolaños-Servín, "Asymptotic
   equivalence of a subclass of WCLT non degenerate GKSL generator", arXiv:2305.10514 (v1),
   https://arxiv.org/abs/2305.10514v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10514.WCLTGenerators

/-!
# Asymptotic Equivalence of WCLT and Circulant GKSL Generators

This module formalizes Section 6 and the eigenvalue distribution corollaries of Bolaños-Servín
(`arXiv:2305.10514v1`):
- **Circulant QMS generator** $\mathcal{L}_C^{(n)}(x) = \tilde{\Phi}^{(n)}(x) - s^{(n)} x$,
  proved to satisfy `IsCirculantQMSGenerator` (Definition 5(2)) and `Matrix.IsQDSGenerator`, with
  cyclic-diagonal block representation $I_n \otimes Q^{(n)}$, $Q^{(n)} = C^{(n)} - s^{(n)} I_n$.
- **Theorem 20**: Asymptotic equivalence
  $\mathcal{L}_T^{(n)} \sim \mathcal{L}_C^{(n)}$ between a sequence of non-degenerate WCLT GKSL
  generators adapted to $\Gamma, \zeta \in \ell^1(\mathbb{Z})$ ($\Gamma_m \ge 0$) and the associated
  sequence of circulant GKSL generators.
- **Spectral distribution corollaries** (Section 1, combining Theorem 2 / `\label{gray-theo}`,
  Equation (1) / `\label{Hoff}`, Theorem 15 / `\label{AE-CP}`, and Theorem 20 / `\label{AE-WCLT}`):
  Convergence of eigenvalue moments for $\Phi^{(n)}$ vs $\tilde{\Phi}^{(n)}$ and
  $\mathcal{L}_T^{(n)}$ vs $\mathcal{L}_C^{(n)}$.

## Source correspondence
- Section 1 (eigenvalue distribution corollaries) and Section 6 (circulant QMS generator
  $\mathcal{L}_C^{(n)}$ and Theorem 20 / `\label{AE-WCLT}`).

## Formalization Notes
- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder

section CirculantQMSGenerator

/-- Circulant GKSL generator $\mathcal{L}_C^{(n)}(x) = \tilde{\Phi}^{(n)}(x) - s^{(n)} x$
constructed from Gray's circulant coefficients $c^{(n)}$ and total decay rate $s^{(n)}$. -/
noncomputable def circulantQMSGenerator (n : ℕ) (c : Fin n → ℝ) (s : ℝ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun x := cpCirculantOp n c x - (s : ℂ) • x
  map_add' x y := by simp only [map_add, smul_add]; abel
  map_smul' α x := by simp only [map_smul, RingHom.id_apply, smul_sub, smul_comm α (s : ℂ)]

theorem circulantQMSGenerator_apply (n : ℕ) (c : Fin n → ℝ) (s : ℝ)
    (x : Matrix (Fin n) (Fin n) ℂ) :
    circulantQMSGenerator n c s x = cpCirculantOp n c x - (s : ℂ) • x := rfl

/-- Evaluation of $\tilde{\Phi}^{(n)}(1_n) = (\sum_{j=0}^{n-1} c_j) 1_n$. -/
theorem cpCirculantOp_one (n : ℕ) (c : Fin n → ℝ) :
    cpCirculantOp n c 1 = ((∑ j : Fin n, c j : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  rw [cpCirculantOp_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum]
    have hunit (j : Fin n) :
        ((cyclicLeftShift n)ᴴ ^ (j : ℕ)) * (cyclicLeftShift n ^ (j : ℕ)) = 1 := by
      induction (j : ℕ) with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ', ← Matrix.mul_assoc,
          Matrix.mul_assoc ((cyclicLeftShift n)ᴴ ^ m),
          cyclicLeftShift_conjTranspose_mul_self, Matrix.mul_one, ih]
    have hterm :
        (∑ j : Fin n, (c (-j) : ℂ) *
          ((cyclicLeftShift n)ᴴ ^ (j : ℕ) * cyclicLeftShift n ^ (j : ℕ)) a a) =
        ∑ j : Fin n, (c (-j) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hunit j, Matrix.one_apply_eq, mul_one]
    rw [hterm]
    exact Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun j ↦ by simp
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [Matrix.mul_one, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [cyclicLeftShift_conjTranspose_pow_apply, cyclicLeftShift_pow_apply]
    split_ifs with h1 h2
    · exfalso; apply hab; ext; exact h1.symm.trans h2
    · simp
    · simp
    · simp

/-- The sum of Gray's circulant coefficients equals
$s^{(n)} = \sum_{m=1}^{n-1} (\Gamma_m^+ + \Gamma_m^-)$ when
$t = \mathrm{wcltDissipativeCoeff}(\Gamma^+, \Gamma^-)$. -/
theorem sum_grayCirculantCoeffReal_wclt (n : ℕ) [NeZero n] (Γp Γm : ℕ → ℝ) :
    (∑ j : Fin n, grayCirculantCoeffReal (wcltDissipativeCoeff Γp Γm) n j) =
      wcltRateSum n Γp Γm := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Fintype.sum_eq_add_sum_compl (⟨0, hn⟩ : Fin n)]
  have h0 : grayCirculantCoeffReal (wcltDissipativeCoeff Γp Γm) n ⟨0, hn⟩ = 0 := by
    simp [grayCirculantCoeffReal_def]
  rw [h0, zero_add]
  have hsplit :
      (∑ j ∈ ({(⟨0, hn⟩ : Fin n)} : Finset (Fin n))ᶜ,
        grayCirculantCoeffReal (wcltDissipativeCoeff Γp Γm) n j) =
      (∑ j ∈ Finset.Ico 1 n, wcltDissipativeCoeff Γp Γm (-(j : ℤ))) +
        ∑ j ∈ Finset.Ico 1 n, wcltDissipativeCoeff Γp Γm ((n : ℤ) - (j : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
      (fun j hj ↦ by
        simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff] at hj
        rw [Finset.mem_Ico]; exact ⟨by omega, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        by
          simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff]
          rw [Finset.mem_Ico] at hm; omega,
        rfl⟩)
      (fun j hj ↦ ?_)
    simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff] at hj
    simp [grayCirculantCoeffReal_def, hj]
  rw [hsplit, wcltRateSum_def, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    have hneg : (-((r + 1 : ℕ) : ℤ)) = Int.negSucc r := rfl
    rw [hneg]; rfl
  · refine Finset.sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun m hm ↦ ⟨n - m,
        by rw [Finset.mem_Ico] at hm ⊢; omega, by rw [Finset.mem_Ico] at hm; omega⟩)
      (fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    obtain ⟨r, hr⟩ : ∃ r, n - j = r + 1 := ⟨n - j - 1, by omega⟩
    have hidx : (n : ℤ) - (j : ℤ) = ((r + 1 : ℕ) : ℤ) := by
      have hsub : (n : ℤ) - (j : ℤ) = ((n - j : ℕ) : ℤ) := (Int.ofNat_sub (by omega)).symm
      rw [hsub, hr]
    rw [hr, hidx]; rfl

/-- Cyclic-diagonal block representation $[\mathcal{L}_C^{(n)}]_b = I_n \otimes Q^{(n)}$, where
$Q^{(n)} = C^{(n)} - s^{(n)} I_n$. -/
theorem cyclicSuperopMatrix_circulantQMSGenerator (n : ℕ) (c : Fin n → ℝ) (s : ℝ) :
    cyclicSuperopMatrix n (circulantQMSGenerator n c s) =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin n)) (Equiv.sigmaEquivProd (Fin n) (Fin n))
        (Matrix.blockDiagonal' (fun _ : Fin n ↦ circulantOfReal n c - (s : ℂ) • 1)) := by
  have hsub :
      cyclicSuperopMatrix n (circulantQMSGenerator n c s) =
        cyclicSuperopMatrix n (cpCirculantOp n c) -
          (s : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
    ext p q
    simp only [cyclicSuperopMatrix_apply, cyclicVec_apply, circulantQMSGenerator_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : cyclicCoordEquiv n p ≠ cyclicCoordEquiv n q :=
        fun h ↦ hpq ((cyclicCoordEquiv n).injective h)
      have h0 :
          (Matrix.single (cyclicCoordEquiv n q).1 (cyclicCoordEquiv n q).2 (1 : ℂ))
            (cyclicCoordEquiv n p).1 (cyclicCoordEquiv n p).2 = 0 := by
        rw [single_one_apply, ite_eq_right]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext h1 h2) hne
      simp [hpq, h0]
  rw [hsub, cyclicSuperopMatrix_cpCirculantOp]
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.reindex_apply,
    smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj, hj]

/-- $\mathcal{L}_C^{(n)}$ satisfies `Matrix.IsQDSGenerator` when $c_j \ge 0$ and
$s = \sum_{j=0}^{n-1} c_j$. -/
theorem isQDSGenerator_circulantQMSGenerator (n : ℕ) (c : Fin n → ℝ)
    (hc : ∀ j : Fin n, 0 ≤ c j) :
    Matrix.IsQDSGenerator (circulantQMSGenerator n c (∑ j : Fin n, c j)) := by
  let L : Fin n → Matrix (Fin n) (Fin n) ℂ := fun j ↦
    (Real.sqrt (c (-j)) : ℂ) • ((cyclicLeftShift n)ᴴ ^ (j : ℕ))
  have hunit (j : Fin n) :
      (cyclicLeftShift n ^ (j : ℕ)) * ((cyclicLeftShift n)ᴴ ^ (j : ℕ)) = 1 := by
    induction (j : ℕ) with
    | zero => simp
    | succ m ih =>
      calc cyclicLeftShift n ^ (m + 1) * (cyclicLeftShift n)ᴴ ^ (m + 1)
          = (cyclicLeftShift n * cyclicLeftShift n ^ m) *
              ((cyclicLeftShift n)ᴴ ^ m * (cyclicLeftShift n)ᴴ) := by rw [pow_succ', pow_succ]
        _ = cyclicLeftShift n * (cyclicLeftShift n ^ m * (cyclicLeftShift n)ᴴ ^ m) *
              (cyclicLeftShift n)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [ih, Matrix.mul_one, mul_eq_one_comm.mp (cyclicLeftShift_conjTranspose_mul_self n)]
  have hconj (j : Fin n) : ((cyclicLeftShift n)ᴴ ^ (j : ℕ))ᴴ = cyclicLeftShift n ^ (j : ℕ) := by
    rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose]
  have hsq (j : Fin n) : ((Real.sqrt (c (-j)) : ℂ) * (Real.sqrt (c (-j)) : ℂ)) = (c (-j) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hc (-j))
  have hLhL (j : Fin n) : (L j)ᴴ * L j = (c (-j) : ℂ) • 1 := by
    dsimp only [L]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hconj j,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq j, hunit j]
  have heq : circulantQMSGenerator n c (∑ j : Fin n, c j) = Matrix.gklsGenerator 0 L := by
    refine LinearMap.ext fun x ↦ ?_
    rw [circulantQMSGenerator_apply, cpCirculantOp_apply, Matrix.gklsGenerator_apply,
      Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add, sub_eq_add_neg,
      Finset.sum_sub_distrib, sub_eq_add_neg]
    refine congrArg₂ (fun (A B : Matrix (Fin n) (Fin n) ℂ) ↦ A + B) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [L]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hconj j,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq j]
    · have hsum_neg : (∑ j : Fin n, c j) = ∑ j : Fin n, c (-j) :=
        (Fintype.sum_equiv (Equiv.neg (Fin n)) (fun j ↦ c (-j)) c (fun j ↦ by simp)).symm
      rw [hsum_neg, Complex.ofReal_sum, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_assoc x (L j)ᴴ (L j), hLhL j, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, ← two_smul ℂ ((c (-j) : ℂ) • x), smul_smul]
      norm_num
  rw [heq]
  exact Matrix.isQDSGenerator_gklsGenerator Matrix.isHermitian_zero L

/-- $\mathcal{L}_C^{(n)}$ is a circulant QMS generator whenever $c_j \ge 0$ and
$s = \sum_{j=0}^{n-1} c_j$. -/
theorem isCirculantQMSGenerator_circulantQMSGenerator (n : ℕ) (c : Fin n → ℝ)
    (hc : ∀ j : Fin n, 0 ≤ c j) :
    IsCirculantQMSGenerator n (circulantQMSGenerator n c (∑ j : Fin n, c j)) := by
  refine ⟨?_, c, 0, hc, Matrix.isHermitian_zero, fun x ↦ ?_⟩
  · intro j x hx
    rw [mem_cyclicDiagSubspace_iff] at hx ⊢
    intro a b hab
    have : NeZero n := ⟨by rintro rfl; exact a.elim0⟩
    rw [circulantQMSGenerator_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hx a b hab,
      mul_zero, sub_zero, cpCirculantOp_apply, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [cyclicLeftShift_conjTranspose_pow_apply, cyclicLeftShift_pow_apply]
    split_ifs with h1 h2
    · have ha : a = r + k := Fin.ext (by simp [Fin.add_def, h1])
      have hb : b = s + k := Fin.ext (by simp [Fin.add_def, h2])
      have hxr : x r s = 0 := hx r s fun hsub ↦ hab (by
        rw [ha, hb, add_sub_add_right_eq_sub]
        exact hsub)
      simp [hxr]
    · simp
    · simp
    · simp
  · simp only [circulantQMSGenerator_apply, cpCirculantOp_one, smul_zero, sub_zero,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Complex.star_def,
      map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal,
      Matrix.conjTranspose_one, neg_mul, mul_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      Complex.ofReal_sum]
    module

end CirculantQMSGenerator

private lemma stdSuperopMatrixFin_add (n : ℕ)
    (Φ Ψ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    stdSuperopMatrixFin n (Φ + Ψ) = stdSuperopMatrixFin n Φ + stdSuperopMatrixFin n Ψ := by
  ext p q
  simp [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply]

private lemma stdSuperopMatrixFin_sub (n : ℕ)
    (Φ Ψ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    stdSuperopMatrixFin n (Φ - Ψ) = stdSuperopMatrixFin n Φ - stdSuperopMatrixFin n Ψ := by
  ext p q
  simp [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply]

private lemma stdSuperopMatrixFin_smul (n : ℕ) (c : ℂ)
    (Φ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    stdSuperopMatrixFin n (c • Φ) = c • stdSuperopMatrixFin n Φ := by
  ext p q
  simp [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply]

private lemma stdSuperopMatrixFin_one (n : ℕ) :
    stdSuperopMatrixFin n (1 : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  ext p q
  simp only [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply,
    one_apply_eq_self, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne :
        (finProdFinEquiv.trans (finCongr (sq n).symm)).symm p ≠
          (finProdFinEquiv.trans (finCongr (sq n).symm)).symm q :=
      fun h ↦ hpq ((finProdFinEquiv.trans (finCongr (sq n).symm)).symm.injective h)
    have h0 :
        (Matrix.single ((finProdFinEquiv.trans (finCongr (sq n).symm)).symm q).1
          ((finProdFinEquiv.trans (finCongr (sq n).symm)).symm q).2 (1 : ℂ))
          ((finProdFinEquiv.trans (finCongr (sq n).symm)).symm p).1
          ((finProdFinEquiv.trans (finCongr (sq n).symm)).symm p).2 = 0 := by
      rw [single_one_apply, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact absurd (Prod.ext h1 h2) hne
    simp only [hpq, ↓reduceIte]
    exact h0

private def posDiagIdx (n j : ℕ) [NeZero n] : DiagIdx n :=
  if hj : 1 ≤ j ∧ j < n then
    ⟨(j : ℤ), by rw [Finset.mem_Icc]; have := NeZero.ne n; omega⟩
  else
    ⟨0, by rw [Finset.mem_Icc]; have := NeZero.ne n; omega⟩

private def negDiagIdx (n j : ℕ) [NeZero n] : DiagIdx n :=
  if hj : 1 ≤ j ∧ j < n then
    ⟨-(j : ℤ), by rw [Finset.mem_Icc]; have := NeZero.ne n; omega⟩
  else
    ⟨0, by rw [Finset.mem_Icc]; have := NeZero.ne n; omega⟩

private lemma sum_fin_ite_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (S : Finset ℕ) (hS : ∀ m : ℕ, m ∈ S ↔ P m ∧ m < n) (f : ℕ → α) :
    (∑ x : Fin n, if P (x : ℕ) then f (x : ℕ) else 0) = ∑ m ∈ S, f m := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (x : Fin n) _ ↦ (x : ℕ))
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact (hS (x : ℕ)).mpr ⟨hx, x.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, ((hS m).mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hS m).mp hm).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

section WCLTAsymptoticEquivalence

/-- Given two sequences $\Gamma, \zeta \in \ell^1(\mathbb{Z})$ with $\Gamma_m \ge 0$ for all
$m \in \mathbb{Z}$, the sequence of non-degenerate WCLT GKSL generators
$\{\mathcal{L}_T^{(n)}\}_{n \ge 1}$ adapted to $\Gamma$ and $\zeta$ is asymptotically equivalent
to the sequence of circulant GKSL generators $\{\mathcal{L}_C^{(n)}\}_{n \ge 1}$:
$\mathcal{L}_T^{(n)} \sim \mathcal{L}_C^{(n)}$. -/
theorem asymptoticallyEquivalent_wcltGenerator_circulantQMSGenerator
    {Γ ζ : ℤ → ℝ} (hΓ_nonneg : ∀ m : ℤ, 0 ≤ Γ m)
    (hΓ_sum : Summable Γ) (hζ_sum : Summable (fun m : ℤ ↦ |ζ m|)) :
    let Γp : ℕ → ℝ := fun m ↦ Γ (m : ℤ)
    let Γm : ℕ → ℝ := fun m ↦ Γ (-(m : ℤ))
    let ζp : ℕ → ℝ := fun m ↦ ζ (m : ℤ)
    let ζm : ℕ → ℝ := fun m ↦ ζ (-(m : ℤ))
    let t : ℤ → ℝ := wcltDissipativeCoeff Γp Γm
    AsymptoticallyEquivalent (d := fun n ↦ n ^ 2)
      (fun n ↦ stdSuperopMatrixFin n (wcltGenerator n Γp Γm ζp ζm))
      (fun n ↦ stdSuperopMatrixFin n
        (circulantQMSGenerator n (grayCirculantCoeffReal t n) (wcltRateSum n Γp Γm))) := by
  intro Γp Γm ζp ζm t
  have hΓp_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m := fun m _ ↦ hΓ_nonneg (m : ℤ)
  have hΓm_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m := fun m _ ↦ hΓ_nonneg (-(m : ℤ))
  have ht_nonneg : ∀ z : ℤ, 0 ≤ t z := wcltDissipativeCoeff_nonneg hΓp_nonneg hΓm_nonneg
  have hΓ_abs : Summable (fun m : ℤ ↦ |Γ m|) :=
    hΓ_sum.congr fun m ↦ (abs_of_nonneg (hΓ_nonneg m)).symm
  have ht_abs : Summable (fun z : ℤ ↦ |t z|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun z ↦ ?_)
      (hΓ_abs.comp_injective neg_injective)
    cases z with
    | ofNat k =>
      cases k with
      | zero => simp [t]
      | succ r =>
        dsimp only [t, Function.comp_apply]
        have h1 : wcltDissipativeCoeff Γp Γm (Int.ofNat (r + 1)) = Γm (r + 1) := rfl
        rw [h1]
        exact le_rfl
    | negSucc r =>
      dsimp only [t, Function.comp_apply]
      have h1 : wcltDissipativeCoeff Γp Γm (Int.negSucc r) = Γp (r + 1) := rfl
      have h2 : -(Int.negSucc r) = ((r + 1 : ℕ) : ℤ) := rfl
      rw [h1, h2]
  have hs_le_norm (n : ℕ) : wcltRateSum n Γp Γm ≤ ∑' m : ℤ, |Γ m| := by
    have hp_sum : Summable (fun k : ℕ ↦ |Γ (k : ℤ)|) :=
      hΓ_abs.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
    have hm_sum : Summable (fun k : ℕ ↦ |Γ (-((k + 1 : ℕ) : ℤ))|) :=
      hΓ_abs.comp_injective (fun a b h ↦ by
        have : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ) := h
        omega)
    have h1 : (∑ m ∈ Finset.Ico 1 n, Γp m) ≤ ∑' k : ℕ, |Γ (k : ℤ)| := by
      calc (∑ m ∈ Finset.Ico 1 n, Γp m)
          ≤ ∑ m ∈ Finset.Ico 1 n, |Γ (m : ℤ)| :=
            Finset.sum_le_sum fun m _ ↦ le_abs_self _
        _ ≤ ∑' k : ℕ, |Γ (k : ℤ)| := hp_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have h2 : (∑ m ∈ Finset.Ico 1 n, Γm m) ≤ ∑' k : ℕ, |Γ (-((k + 1 : ℕ) : ℤ))| := by
      have hshift :
          (∑ m ∈ Finset.Ico 1 n, Γm m) =
            ∑ k ∈ Finset.range (n - 1), |Γ (-((k + 1 : ℕ) : ℤ))| := by
        refine Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨k + 1, by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega, by omega⟩)
          (fun m hm ↦ ?_)
        rw [Finset.mem_Ico] at hm
        have hm1 : ((m - 1 + 1 : ℕ) : ℤ) = (m : ℤ) := by omega
        dsimp only [Γm]
        rw [hm1, abs_of_nonneg (hΓ_nonneg _)]
      rw [hshift]
      exact hm_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have hsplit_Z :
        (∑' k : ℕ, |Γ (k : ℤ)|) + (∑' k : ℕ, |Γ (-((k + 1 : ℕ) : ℤ))|) = ∑' m : ℤ, |Γ m| := by
      have hfun :
          (fun c : ℕ ⊕ ℕ ↦ |Γ (Equiv.intEquivNatSumNat.symm c)|) =
            Sum.elim (fun k : ℕ ↦ |Γ (k : ℤ)|) (fun k : ℕ ↦ |Γ (-((k + 1 : ℕ) : ℤ))|) := by
        ext c; cases c <;> rfl
      have hsum_elim :
          HasSum (fun c : ℕ ⊕ ℕ ↦ |Γ (Equiv.intEquivNatSumNat.symm c)|)
            ((∑' k : ℕ, |Γ (k : ℤ)|) + ∑' k : ℕ, |Γ (-((k + 1 : ℕ) : ℤ))|) := by
        rw [hfun]
        exact hp_sum.hasSum.sum hm_sum.hasSum
      exact ((Equiv.intEquivNatSumNat.symm.hasSum_iff (f := fun m : ℤ ↦ |Γ m|)).mp
        hsum_elim).tsum_eq.symm
    rw [wcltRateSum_def, Finset.sum_add_distrib]
    linarith
  have hsTilde_le_norm (n : ℕ) :
      (∑ m ∈ Finset.Ico 1 n, (|ζp m| + |ζm m|)) ≤ ∑' m : ℤ, |ζ m| := by
    have hp_sum : Summable (fun k : ℕ ↦ |ζ (k : ℤ)|) :=
      hζ_sum.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
    have hm_sum : Summable (fun k : ℕ ↦ |ζ (-((k + 1 : ℕ) : ℤ))|) :=
      hζ_sum.comp_injective (fun a b h ↦ by
        have : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ) := h
        omega)
    have h1 : (∑ m ∈ Finset.Ico 1 n, |ζp m|) ≤ ∑' k : ℕ, |ζ (k : ℤ)| :=
      hp_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have h2 : (∑ m ∈ Finset.Ico 1 n, |ζm m|) ≤ ∑' k : ℕ, |ζ (-((k + 1 : ℕ) : ℤ))| := by
      have hshift :
          (∑ m ∈ Finset.Ico 1 n, |ζm m|) =
            ∑ k ∈ Finset.range (n - 1), |ζ (-((k + 1 : ℕ) : ℤ))| := by
        refine Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨k + 1, by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega, by omega⟩)
          (fun m hm ↦ ?_)
        rw [Finset.mem_Ico] at hm
        have hm1 : ((m - 1 + 1 : ℕ) : ℤ) = (m : ℤ) := by omega
        dsimp only [ζm]
        rw [hm1]
      rw [hshift]
      exact hm_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have hsplit_Z :
        (∑' k : ℕ, |ζ (k : ℤ)|) + (∑' k : ℕ, |ζ (-((k + 1 : ℕ) : ℤ))|) = ∑' m : ℤ, |ζ m| := by
      have hfun :
          (fun c : ℕ ⊕ ℕ ↦ |ζ (Equiv.intEquivNatSumNat.symm c)|) =
            Sum.elim (fun k : ℕ ↦ |ζ (k : ℤ)|) (fun k : ℕ ↦ |ζ (-((k + 1 : ℕ) : ℤ))|) := by
        ext c; cases c <;> rfl
      have hsum_elim :
          HasSum (fun c : ℕ ⊕ ℕ ↦ |ζ (Equiv.intEquivNatSumNat.symm c)|)
            ((∑' k : ℕ, |ζ (k : ℤ)|) + ∑' k : ℕ, |ζ (-((k + 1 : ℕ) : ℤ))|) := by
        rw [hfun]
        exact hp_sum.hasSum.sum hm_sum.hasSum
      exact ((Equiv.intEquivNatSumNat.symm.hasSum_iff (f := fun m : ℤ ↦ |ζ m|)).mp
        hsum_elim).tsum_eq.symm
    rw [Finset.sum_add_distrib]
    linarith
  let normΓ : ℝ := ∑' m : ℤ, |Γ m|
  let normζ : ℝ := ∑' m : ℤ, |ζ m|
  have hnormΓ_nonneg : 0 ≤ normΓ := tsum_nonneg fun _ ↦ abs_nonneg _
  have hnormζ_nonneg : 0 ≤ normζ := tsum_nonneg fun _ ↦ abs_nonneg _
  have htC : Summable (fun z : ℤ ↦ ‖(t z : ℂ)‖) := by
    simpa [Complex.norm_real] using ht_abs
  have htsum_t_le : (∑' z : ℤ, ‖(t z : ℂ)‖) ≤ normΓ := by
    simp only [Complex.norm_real]
    calc (∑' z : ℤ, |t z|) ≤ ∑' z : ℤ, |Γ (-z)| :=
          ht_abs.tsum_le_tsum (fun z ↦ by
            cases z with
            | ofNat k =>
              cases k with
              | zero => simp [t]
              | succ r =>
                have hval : t (Int.ofNat (r + 1)) = Γ (-Int.ofNat (r + 1)) := rfl
                rw [hval]
            | negSucc r =>
              have hval : t (Int.negSucc r) = Γ (-(Int.negSucc r)) := rfl
              rw [hval])
            (hΓ_abs.comp_injective neg_injective)
      _ = normΓ := Equiv.tsum_eq (Equiv.neg ℤ) (fun z ↦ |Γ z|)
  refine AsymptoticallyEquivalent.of_le_bound
    (M := 3 * normΓ + Real.sqrt (normΓ ^ 2 + normζ ^ 2)) ?_ ?_
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    refine ⟨?_, ?_⟩
    · have hadd :
          stdSuperopMatrixFin n (wcltGenerator n Γp Γm ζp ζm) =
            stdSuperopMatrixFin n (cpToeplitzOp n t) +
              stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm) := by
        rw [wcltGenerator_def, stdSuperopMatrixFin_add]
      rw [hadd]
      have h1 : Matrix.l2OpNorm (stdSuperopMatrixFin n (cpToeplitzOp n t)) ≤ normΓ := by
        rw [cpToeplitzOp_l2OpNorm]
        exact (l2OpNorm_toeplitz_le_tsum htC n).trans htsum_t_le
      have h2 :
          Matrix.l2OpNorm (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm)) ≤
            Real.sqrt (normΓ ^ 2 + normζ ^ 2) := by
        have h := wcltNonDissipativeOp_l2OpNorm_le n Γp Γm ζp ζm hΓp_nonneg hΓm_nonneg
        dsimp only at h
        refine h.trans (Real.sqrt_le_sqrt (add_le_add ?_ ?_))
        · exact pow_le_pow_left₀
            (Finset.sum_nonneg fun m hm ↦ add_nonneg
              (hΓp_nonneg m (Finset.mem_Ico.mp hm).1)
              (hΓm_nonneg m (Finset.mem_Ico.mp hm).1))
            (hs_le_norm n) 2
        · exact pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
            (hsTilde_le_norm n) 2
      calc Matrix.l2OpNorm
            (stdSuperopMatrixFin n (cpToeplitzOp n t) +
              stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm))
          ≤ Matrix.l2OpNorm (stdSuperopMatrixFin n (cpToeplitzOp n t)) +
              Matrix.l2OpNorm (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm)) :=
            Matrix.l2OpNorm_add_le _ _
        _ ≤ normΓ + Real.sqrt (normΓ ^ 2 + normζ ^ 2) := add_le_add h1 h2
        _ ≤ 3 * normΓ + Real.sqrt (normΓ ^ 2 + normζ ^ 2) := by linarith
    · have hsub :
          stdSuperopMatrixFin n
              (circulantQMSGenerator n (grayCirculantCoeffReal t n) (wcltRateSum n Γp Γm)) =
            stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n)) -
              (wcltRateSum n Γp Γm : ℂ) • 1 := by
        rw [show circulantQMSGenerator n (grayCirculantCoeffReal t n) (wcltRateSum n Γp Γm) =
            cpCirculantOp n (grayCirculantCoeffReal t n) - (wcltRateSum n Γp Γm : ℂ) • 1 from by
            ext x; rfl,
          stdSuperopMatrixFin_sub, stdSuperopMatrixFin_smul, stdSuperopMatrixFin_one]
      rw [hsub]
      have h1 :
          Matrix.l2OpNorm
              (stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) ≤
            2 * normΓ := by
        rw [cpCirculantOp_l2OpNorm, circulantOfReal_grayCirculantCoeffReal]
        exact (l2OpNorm_grayCirculantMatrix_le_tsum htC n).trans
          (htsum_t_le.trans (by linarith))
      have h2 :
          Matrix.l2OpNorm
              ((wcltRateSum n Γp Γm : ℂ) •
                (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℂ)) ≤ normΓ := by
        have hpos_dim : 0 < n ^ 2 := by positivity
        have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp hpos_dim
        rw [Matrix.l2OpNorm_smul, Matrix.l2OpNorm_one, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ wcltRateSum n Γp Γm from
            Finset.sum_nonneg fun m hm ↦ add_nonneg
              (hΓp_nonneg m (Finset.mem_Ico.mp hm).1) (hΓm_nonneg m (Finset.mem_Ico.mp hm).1))]
        exact hs_le_norm n
      calc Matrix.l2OpNorm
            (stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n)) -
              (wcltRateSum n Γp Γm : ℂ) • 1)
          = Matrix.l2OpNorm
              (stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n)) +
                -(((wcltRateSum n Γp Γm : ℂ) •
                  (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℂ)))) := by
            rw [sub_eq_add_neg]
        _ ≤ Matrix.l2OpNorm
              (stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) +
              Matrix.l2OpNorm (-(((wcltRateSum n Γp Γm : ℂ) •
                (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℂ)))) :=
            Matrix.l2OpNorm_add_le _ _
        _ = Matrix.l2OpNorm
              (stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) +
              Matrix.l2OpNorm ((wcltRateSum n Γp Γm : ℂ) •
                (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℂ)) := by
            rw [Matrix.l2OpNorm_neg]
        _ ≤ 2 * normΓ + normΓ := add_le_add h1 h2
        _ ≤ 3 * normΓ + Real.sqrt (normΓ ^ 2 + normζ ^ 2) := by
            linarith [Real.sqrt_nonneg (normΓ ^ 2 + normζ ^ 2)]
  · -- Normalized Hilbert-Schmidt convergence `|L_T^{(n)} - L_C^{(n)}|_{n^2} → 0`:
    have hCP_tendsto := (asymptoticallyEquivalent_cpToeplitzOp_cpCirculantOp ht_abs).2
    -- Drift difference `|Ψ^{(n)} + s^{(n)} I_{n^2}|_{n^2} → 0`:
    have hdrift_sq_tendsto :
        Filter.Tendsto
          (fun n : ℕ ↦
            normHsNorm (n ^ 2)
              (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
                (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2)
          Filter.atTop (nhds 0) := by
      have hΓ_nat_sum : Summable (fun m : ℕ ↦ Γp m + Γm m) := by
        have hp : Summable (fun m : ℕ ↦ |Γ (m : ℤ)|) :=
          hΓ_abs.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
        have hm : Summable (fun m : ℕ ↦ |Γ (-(m : ℤ))|) :=
          hΓ_abs.comp_injective (fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h))
        exact (hp.add hm).congr fun m ↦ by
          dsimp only [Γp, Γm]
          rw [abs_of_nonneg (hΓ_nonneg _), abs_of_nonneg (hΓ_nonneg _)]
      have hζ_nat_sum : Summable (fun m : ℕ ↦ |ζp m| + |ζm m|) := by
        have hp : Summable (fun m : ℕ ↦ |ζ (m : ℤ)|) :=
          hζ_sum.comp_injective (fun _ _ h ↦ Int.ofNat.inj h)
        have hm : Summable (fun m : ℕ ↦ |ζ (-(m : ℤ))|) :=
          hζ_sum.comp_injective (fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h))
        exact hp.add hm
      have hkron_Γ :
          Filter.Tendsto
            (fun n : ℕ ↦
              (2 * normΓ) * ((1 / (n : ℝ)) *
                ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)))
            Filter.atTop (nhds 0) := by
        simpa using (tendsto_one_div_mul_sum_mul_of_summable
          (fun m ↦ add_nonneg (hΓ_nonneg _) (hΓ_nonneg _)) hΓ_nat_sum).const_mul (2 * normΓ)
      have hkron_ζ :
          Filter.Tendsto
            (fun n : ℕ ↦
              (2 * normζ) * ((1 / (n : ℝ)) *
                ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|)))
            Filter.atTop (nhds 0) := by
        simpa using (tendsto_one_div_mul_sum_mul_of_summable
          (fun m ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hζ_nat_sum).const_mul (2 * normζ)
      have hbound_tendsto :
          Filter.Tendsto
            (fun n : ℕ ↦
              (2 * normΓ) * ((1 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) +
                (2 * normζ) * ((1 / (n : ℝ)) *
                  ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|)))
            Filter.atTop (nhds 0) := by
        simpa using hkron_Γ.add hkron_ζ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
        (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
      cases n with
      | zero => simp [normHsNorm_def]
      | succ r =>
        let n := r + 1
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn0 : 0 < n := by omega
        have hdiag_shift :
            diagSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
              (wcltRateSum n Γp Γm : ℂ) • 1 =
            Matrix.blockDiagonal' (fun l : DiagIdx n ↦
              wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) := by
          rw [diagSuperopMatrix_wcltNonDissipativeOp]
          ext p q
          rcases p with ⟨l₁, a⟩
          rcases q with ⟨l₂, b⟩
          by_cases hl : l₁ = l₂
          · subst hl; simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
          · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl, hl]
        let e : (Fin n × Fin n) ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (sq n).symm)
        have hreidx_tot :
            stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
              (wcltRateSum n Γp Γm : ℂ) • 1 =
            Matrix.reindex e e
              (stdSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
                (wcltRateSum n Γp Γm : ℂ) • 1) := by
          ext p q
          by_cases hpq : p = q
          · subst hpq; simp [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply, e]
          · simp [stdSuperopMatrixFin_apply, stdSuperopMatrix_apply, hpq]
            rfl
        rw [normHsNorm_sq, Nat.cast_pow, hreidx_tot, hsNorm_reindex,
          ← hsNorm_reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm]
        have hreidx_sum :
            Matrix.reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm
              (stdSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
                (wcltRateSum n Γp Γm : ℂ) • 1) =
            diagSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
              (wcltRateSum n Γp Γm : ℂ) • 1 := by
          ext p q
          simp only [Matrix.reindex_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            diagSuperopMatrix_eq_reindex, smul_eq_mul]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hne : diagCoordEquiv n p ≠ diagCoordEquiv n q :=
              fun h ↦ hpq ((diagCoordEquiv n).injective h)
            simp [hpq, hne]
        rw [hreidx_sum, hdiag_shift, hsNorm_blockDiagonal'_sq]
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
          rw [Finset.mem_Icc]; omega
        let l₀ : DiagIdx n := ⟨0, h0_mem⟩
        rw [Fintype.sum_eq_add_sum_compl l₀]
        -- `l = 0` diagonal block contribution:
        have hL0 :
            hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l₀ + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2 ≤
              normΓ * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) := by
          rw [hsNorm_sq]
          have hsum0 :
              (∑ a : Fin (n - l₀.1.natAbs), ∑ b : Fin (n - l₀.1.natAbs),
                Complex.normSq
                  ((wcltDriftDiagBlock n Γp Γm ζp ζm l₀ + (wcltRateSum n Γp Γm : ℂ) • 1) a b)) =
              ∑ k ∈ Finset.range n,
                (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k) ^ 2 := by
            have h1 :
                (∑ a : Fin (n - l₀.1.natAbs), ∑ b : Fin (n - l₀.1.natAbs),
                  Complex.normSq
                    ((wcltDriftDiagBlock n Γp Γm ζp ζm l₀ + (wcltRateSum n Γp Γm : ℂ) • 1) a b)) =
                ∑ a : Fin (n - l₀.1.natAbs),
                  (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_eq_single a]
              · simp [wcltDriftDiagBlock_def, l₀, Complex.normSq_apply]
                ring
              · intro b _ hba
                simp [wcltDriftDiagBlock_def, l₀, Ne.symm hba]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            rw [h1]
            refine Finset.sum_bij (fun (a : Fin (n - l₀.1.natAbs)) _ ↦ (a : ℕ))
              (fun a _ ↦ Finset.mem_range.mpr (by have := a.2; dsimp [l₀] at this; omega))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; dsimp [l₀]; omega⟩,
                Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum0]
          calc ∑ k ∈ Finset.range n, (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k) ^ 2
              ≤ ∑ k ∈ Finset.range n,
                  normΓ * (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hdiff0 : 0 ≤ wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k := by
                  linarith [wcltRatePartialSum_le_wcltRateSum n Γp Γm hΓp_nonneg hΓm_nonneg k
                    (Finset.mem_range.mp hk)]
                have hdiff_le : wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k ≤ normΓ := by
                  have h0 := wcltRatePartialSum_nonneg n Γp Γm hΓp_nonneg hΓm_nonneg k
                  linarith [hs_le_norm n]
                rw [sq]
                exact mul_le_mul_of_nonneg_right hdiff_le hdiff0
            _ = normΓ * ∑ k ∈ Finset.range n,
                  (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k) := by
                rw [← Finset.mul_sum]
            _ = normΓ * ∑ k ∈ Finset.range n,
                  ((∑ m ∈ Finset.Ico (n - k) n, Γp m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m) := by
                congr 1
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                exact wcltRateSum_sub_wcltRatePartialSum n Γp Γm k (Finset.mem_range.mp hk)
            _ = normΓ * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) := by
                rw [sum_wcltRateTail]
        -- Off-diagonal `l ≠ 0` contribution:
        have hL_off :
            (∑ l ∈ ({l₀} : Finset (DiagIdx n))ᶜ,
              hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2) ≤
            normΓ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) +
              2 * normζ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|)) := by
          have hpair :
              (∑ l ∈ ({l₀} : Finset (DiagIdx n))ᶜ,
                hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2) =
              2 * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                ((wcltRateSum n Γp Γm -
                    (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2) ^ 2 +
                  (wcltFreqPartialSum n ζp ζm k - wcltFreqPartialSum n ζp ζm (k + j)) ^ 2) := by
            have hblock_eval (l : DiagIdx n) (hl0 : l.1 ≠ 0) :
                hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2 =
                ∑ k ∈ Finset.range (n - l.1.natAbs),
                  ((wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k +
                        wcltRatePartialSum n Γp Γm (k + l.1.natAbs)) / 2) ^ 2 +
                    (wcltFreqPartialSum n ζp ζm k -
                      wcltFreqPartialSum n ζp ζm (k + l.1.natAbs)) ^ 2) := by
              rw [hsNorm_sq]
              have h1 :
                  (∑ a : Fin (n - l.1.natAbs), ∑ b : Fin (n - l.1.natAbs),
                    Complex.normSq
                      ((wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) a b)) =
                  ∑ a : Fin (n - l.1.natAbs),
                    ((wcltRateSum n Γp Γm -
                        (wcltRatePartialSum n Γp Γm (a : ℕ) +
                          wcltRatePartialSum n Γp Γm ((a : ℕ) + l.1.natAbs)) / 2) ^ 2 +
                      (wcltFreqPartialSum n ζp ζm (a : ℕ) -
                        wcltFreqPartialSum n ζp ζm ((a : ℕ) + l.1.natAbs)) ^ 2) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_eq_single a]
                · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
                    smul_eq_mul, mul_one, wcltDriftDiagBlock_def, Matrix.diagonal_apply_eq, hl0,
                    ↓reduceIte]
                  set signL : ℝ := if 0 < l.1 then 1 else -1
                  have hsign2 : signL ^ 2 = 1 := by
                    dsimp only [signL]; split_ifs <;> norm_num
                  set x : ℝ := wcltRateSum n Γp Γm -
                    (wcltRatePartialSum n Γp Γm (a : ℕ) +
                      wcltRatePartialSum n Γp Γm ((a : ℕ) + l.1.natAbs)) / 2
                  set y : ℝ := wcltFreqPartialSum n ζp ζm (a : ℕ) -
                    wcltFreqPartialSum n ζp ζm ((a : ℕ) + l.1.natAbs)
                  have heqC :
                      -((((wcltRatePartialSum n Γp Γm (a : ℕ) +
                            wcltRatePartialSum n Γp Γm ((a : ℕ) + l.1.natAbs)) / 2 : ℝ) : ℂ) +
                        Complex.I * ((signL * y : ℝ) : ℂ)) + (wcltRateSum n Γp Γm : ℂ) =
                      (x : ℂ) + Complex.I * ((-signL * y : ℝ) : ℂ) := by
                    simp only [x, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
                    ring
                  rw [heqC, Complex.normSq_apply]
                  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
                    Complex.add_im, Complex.mul_im, one_mul, zero_add]
                  calc x * x + -signL * y * (-signL * y)
                      = x ^ 2 + signL ^ 2 * y ^ 2 := by ring
                    _ = x ^ 2 + y ^ 2 := by rw [hsign2, one_mul]
                · intro b _ hba
                  simp [wcltDriftDiagBlock_def, Ne.symm hba]
                · intro ha; exact absurd (Finset.mem_univ a) ha
              rw [h1]
              refine Finset.sum_bij (fun (a : Fin (n - l.1.natAbs)) _ ↦ (a : ℕ))
                (fun a _ ↦ Finset.mem_range.mpr a.2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            let fPos : ℕ → DiagIdx n := fun j ↦ posDiagIdx (r + 1) j
            let fNeg : ℕ → DiagIdx n := fun j ↦ negDiagIdx (r + 1) j
            have hpos_val (j : ℕ) (hj : j ∈ Finset.Ico 1 n) : (fPos j).1 = (j : ℤ) := by
              rw [Finset.mem_Ico] at hj
              have hj' : 1 ≤ j ∧ j < r + 1 := hj
              dsimp only [fPos, posDiagIdx]
              split_ifs; rfl
            have hneg_val (j : ℕ) (hj : j ∈ Finset.Ico 1 n) : (fNeg j).1 = -(j : ℤ) := by
              rw [Finset.mem_Ico] at hj
              have hj' : 1 ≤ j ∧ j < r + 1 := hj
              dsimp only [fNeg, negDiagIdx]
              split_ifs; rfl
            have hpos_j :
                (∑ j ∈ Finset.Ico 1 n,
                  hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm (fPos j) +
                    (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2) =
                ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                  ((wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k +
                        wcltRatePartialSum n Γp Γm (k + j)) / 2) ^ 2 +
                    (wcltFreqPartialSum n ζp ζm k -
                      wcltFreqPartialSum n ζp ζm (k + j)) ^ 2) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' := Finset.mem_Ico.mp hj
              have hv := hpos_val j hj
              have hne : (fPos j).1 ≠ 0 := by rw [hv]; omega
              have habs : (fPos j).1.natAbs = j := by rw [hv, Int.natAbs_natCast]
              simpa [habs] using hblock_eval (fPos j) hne
            have hneg_j :
                (∑ j ∈ Finset.Ico 1 n,
                  hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm (fNeg j) +
                    (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2) =
                ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                  ((wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k +
                        wcltRatePartialSum n Γp Γm (k + j)) / 2) ^ 2 +
                    (wcltFreqPartialSum n ζp ζm k -
                      wcltFreqPartialSum n ζp ζm (k + j)) ^ 2) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' := Finset.mem_Ico.mp hj
              have hv := hneg_val j hj
              have hne : (fNeg j).1 ≠ 0 := by rw [hv]; omega
              have habs : (fNeg j).1.natAbs = j := by
                rw [hv, Int.natAbs_neg, Int.natAbs_natCast]
              simpa [habs] using hblock_eval (fNeg j) hne
            have hsplit_compl :
                (∑ l ∈ ({l₀} : Finset (DiagIdx n))ᶜ,
                  hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2) =
                (∑ j ∈ Finset.Ico 1 n,
                  hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm (fPos j) +
                    (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2) +
                ∑ j ∈ Finset.Ico 1 n,
                  hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm (fNeg j) +
                    (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2 := by
              let Spos : Finset (DiagIdx n) := Finset.Ico 1 n |>.image fPos
              let Sneg : Finset (DiagIdx n) := Finset.Ico 1 n |>.image fNeg
              have hunion : ({l₀} : Finset (DiagIdx n))ᶜ = Spos ∪ Sneg := by
                ext l
                simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_union,
                  Finset.mem_image, Spos, Sneg, l₀]
                constructor
                · intro hl
                  have hl0 : l.1 ≠ 0 := fun h ↦ hl (Subtype.ext h)
                  have hm := Finset.mem_Icc.mp l.2
                  by_cases hpos : 0 < l.1
                  · left
                    have hj : l.1.toNat ∈ Finset.Ico 1 n := by
                      rw [Finset.mem_Ico]; dsimp [n] at hm ⊢; omega
                    refine ⟨l.1.toNat, hj, Subtype.ext ?_⟩
                    rw [hpos_val _ hj]; omega
                  · right
                    have hj : (-l.1).toNat ∈ Finset.Ico 1 n := by
                      rw [Finset.mem_Ico]; dsimp [n] at hm ⊢; omega
                    refine ⟨(-l.1).toNat, hj, Subtype.ext ?_⟩
                    rw [hneg_val _ hj]; omega
                · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> intro h <;>
                    have hv := congrArg Subtype.val h <;>
                    have hj' := Finset.mem_Ico.mp hj
                  · rw [hpos_val j hj] at hv; dsimp at hv; omega
                  · rw [hneg_val j hj] at hv; dsimp at hv; omega
              have hdisj : Disjoint Spos Sneg := by
                rw [Finset.disjoint_left]
                intro l h1 h2
                simp only [Finset.mem_image, Spos, Sneg] at h1 h2
                rcases h1 with ⟨j₁, hj₁, rfl⟩
                rcases h2 with ⟨j₂, hj₂, h⟩
                have hv := congrArg Subtype.val h
                rw [hpos_val j₁ hj₁, hneg_val j₂ hj₂] at hv
                have hj₁' := Finset.mem_Ico.mp hj₁
                omega
              have hinj_pos : Set.InjOn fPos (Finset.Ico 1 n) := by
                intro j₁ hj₁ j₂ hj₂ h
                have hv := congrArg Subtype.val h
                rw [hpos_val j₁ hj₁, hpos_val j₂ hj₂] at hv
                exact Int.ofNat.inj hv
              have hinj_neg : Set.InjOn fNeg (Finset.Ico 1 n) := by
                intro j₁ hj₁ j₂ hj₂ h
                have hv := congrArg Subtype.val h
                rw [hneg_val j₁ hj₁, hneg_val j₂ hj₂] at hv
                exact Int.ofNat.inj (neg_inj.mp hv)
              rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj_pos,
                Finset.sum_image hinj_neg]
            rw [hsplit_compl, hpos_j, hneg_j, two_mul]
          rw [hpair]
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
          rw [mul_add]
          refine add_le_add ?_ ?_
          · -- Real rate average bound:
            calc 2 * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                  (wcltRateSum n Γp Γm -
                    (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2) ^ 2
                ≤ 2 * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                    normΓ * (wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
                    Finset.sum_le_sum fun k hk ↦ ?_) zero_le_two
                  rw [Finset.mem_Ico] at hj
                  rw [Finset.mem_range] at hk
                  have havg_le := wcltRatePartialSum_avg_le n Γp Γm hΓp_nonneg hΓm_nonneg j k
                    (by omega)
                  have havg0 : 0 ≤ (wcltRatePartialSum n Γp Γm k +
                      wcltRatePartialSum n Γp Γm (k + j)) / 2 :=
                    div_nonneg (add_nonneg
                      (wcltRatePartialSum_nonneg n Γp Γm hΓp_nonneg hΓm_nonneg _)
                      (wcltRatePartialSum_nonneg n Γp Γm hΓp_nonneg hΓm_nonneg _)) zero_le_two
                  have hdiff0 : 0 ≤ wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2 := by
                    linarith
                  have hdiff_le : wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2 ≤
                      normΓ := by
                    linarith [hs_le_norm n]
                  rw [sq]
                  exact mul_le_mul_of_nonneg_right hdiff_le hdiff0
              _ = 2 * normΓ * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                    (wcltRateSum n Γp Γm -
                      (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2) := by
                  simp_rw [← Finset.mul_sum]; ring
              _ = 2 * normΓ *
                    ((((n - 1 : ℕ) : ℝ) / 2) *
                      ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) := by
                  rw [sum_wcltRateSum_sub_avg]
                _ ≤ normΓ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) := by
                  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
                  have hsum0 : 0 ≤ ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) :=
                    Finset.sum_nonneg fun m hm ↦ mul_nonneg (Nat.cast_nonneg _)
                      (add_nonneg (hΓp_nonneg m (Finset.mem_Ico.mp hm).1)
                        (hΓm_nonneg m (Finset.mem_Ico.mp hm).1))
                  nlinarith
              _ = ∑ m ∈ Finset.Ico 1 n, normΓ * ((n : ℝ) * ((m : ℝ) * (Γp m + Γm m))) := by
                  simp_rw [Finset.mul_sum]
          · -- Imaginary frequency difference bound:
            have hfreq_term (j : ℕ) (hj : j ∈ Finset.Ico 1 n) (k : ℕ)
                (hk : k ∈ Finset.range (n - j)) :
                (wcltFreqPartialSum n ζp ζm k - wcltFreqPartialSum n ζp ζm (k + j)) ^ 2 ≤
                  normζ * ((∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) +
                    ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|) := by
              rw [Finset.mem_Ico] at hj
              rw [Finset.mem_range] at hk
              have hexact :
                  wcltFreqPartialSum n ζp ζm k - wcltFreqPartialSum n ζp ζm (k + j) =
                  (∑ m ∈ Finset.Ico (n - (k + j)) (n - k), ζp m) -
                    ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), ζm m := by
                simp only [wcltFreqPartialSum_def]
                have hp_split :
                    (∑ m ∈ Finset.Icc 1 (n - 1 - k), ζp m) =
                      (∑ m ∈ Finset.Icc 1 (n - 1 - (k + j)), ζp m) +
                        ∑ m ∈ Finset.Ico (n - (k + j)) (n - k), ζp m := by
                  have heq1 : Finset.Icc 1 (n - 1 - k) = Finset.Ico 1 (n - k) := by
                    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                  have heq2 : Finset.Icc 1 (n - 1 - (k + j)) = Finset.Ico 1 (n - (k + j)) := by
                    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                  rw [heq1, heq2, Finset.sum_Ico_consecutive _
                    (by omega : 1 ≤ n - (k + j)) (by omega : n - (k + j) ≤ n - k)]
                have hm_split :
                    (∑ m ∈ Finset.Icc 1 (k + j), ζm m) =
                      (∑ m ∈ Finset.Icc 1 k, ζm m) +
                        ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), ζm m := by
                  have heq1 : Finset.Icc 1 (k + j) = Finset.Ico 1 (k + j + 1) := by
                    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                  have heq2 : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
                    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                  rw [heq1, heq2, Finset.sum_Ico_consecutive _
                    (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ k + j + 1)]
                linarith
              have habs_le :
                  |wcltFreqPartialSum n ζp ζm k - wcltFreqPartialSum n ζp ζm (k + j)| ≤
                    (∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) +
                      ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m| := by
                rw [hexact]
                simpa [sub_eq_add_neg] using
                  (abs_add_le (∑ m ∈ Finset.Ico (n - (k + j)) (n - k), ζp m)
                    (-∑ m ∈ Finset.Ico (k + 1) (k + j + 1), ζm m)).trans
                    (by
                      rw [abs_neg]
                      exact add_le_add (Finset.abs_sum_le_sum_abs _ _)
                        (Finset.abs_sum_le_sum_abs _ _))
              have hsub1 : Finset.Ico (n - (k + j)) (n - k) ⊆ Finset.Ico 1 n :=
                Finset.Ico_subset_Ico (by dsimp [n] at *; omega) (by dsimp [n] at *; omega)
              have hsub2 : Finset.Ico (k + 1) (k + j + 1) ⊆ Finset.Ico 1 n :=
                Finset.Ico_subset_Ico (by dsimp [n] at *; omega) (by dsimp [n] at *; omega)
              have habs_le_norm :
                  |wcltFreqPartialSum n ζp ζm k - wcltFreqPartialSum n ζp ζm (k + j)| ≤ normζ := by
                refine habs_le.trans ((add_le_add
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ abs_nonneg _)
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ abs_nonneg _)).trans ?_)
                simpa [Finset.sum_add_distrib] using hsTilde_le_norm n
              rw [← sq_abs, sq]
              exact mul_le_mul habs_le_norm habs_le (abs_nonneg _) hnormζ_nonneg
            have hdouble_count :
                (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                  ((∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) +
                    ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|)) ≤
                (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|) := by
              -- Each `m ∈ Ico 1 n` appears in `m * (n - m) ≤ n * m` pairs `(j, k)`
              have hp_count :
                  (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                    ∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) ≤
                  (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * |ζp m| := by
                let P := Finset.univ.filter (fun q : Fin n × Fin n × Fin n ↦
                  1 ≤ (q.1 : ℕ) ∧ (q.2.1 : ℕ) < n - (q.1 : ℕ) ∧
                    n - ((q.2.1 : ℕ) + (q.1 : ℕ)) ≤ (q.2.2 : ℕ) ∧
                    (q.2.2 : ℕ) < n - (q.2.1 : ℕ))
                have hP :
                    (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                      ∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) =
                    ∑ q ∈ P, |ζp (q.2.2 : ℕ)| := by
                  rw [Finset.sum_filter, Fintype.sum_prod_type]
                  simp_rw [Fintype.sum_prod_type]
                  have hnest :
                      (∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
                        if 1 ≤ (j : ℕ) ∧ (k : ℕ) < n - (j : ℕ) ∧
                          n - ((k : ℕ) + (j : ℕ)) ≤ (m : ℕ) ∧ (m : ℕ) < n - (k : ℕ)
                        then |ζp (m : ℕ)| else 0) =
                      ∑ j : Fin n, if 1 ≤ (j : ℕ) then
                        ∑ k : Fin n, if (k : ℕ) < n - (j : ℕ) then
                          ∑ m : Fin n,
                            if n - ((k : ℕ) + (j : ℕ)) ≤ (m : ℕ) ∧ (m : ℕ) < n - (k : ℕ)
                            then |ζp (m : ℕ)| else 0
                        else 0
                      else 0 := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    by_cases hj1 : 1 ≤ (j : ℕ)
                    · simp only [hj1, true_and, ↓reduceIte]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      by_cases hk1 : (k : ℕ) < n - (j : ℕ)
                      · simp [hk1]
                      · simp [hk1]
                    · simp [hj1]
                  rw [hnest]
                  symm
                  refine (sum_fin_ite_eq n (fun j ↦ 1 ≤ j) (Finset.Ico 1 n)
                    (fun j ↦ by simp only [Finset.mem_Ico])
                    (fun j ↦ ∑ k : Fin n, if (k : ℕ) < n - j then
                      ∑ m : Fin n, if n - (k + j) ≤ (m : ℕ) ∧ (m : ℕ) < n - k
                        then |ζp (m : ℕ)| else 0
                      else 0)).trans ?_
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  refine (sum_fin_ite_eq n (fun k ↦ k < n - j) (Finset.range (n - j))
                    (fun k ↦ by simp only [Finset.mem_range]; omega)
                    (fun k ↦ ∑ m : Fin n, if n - (k + j) ≤ (m : ℕ) ∧ (m : ℕ) < n - k
                      then |ζp (m : ℕ)| else 0)).trans ?_
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  exact sum_fin_ite_eq n
                    (fun m ↦ n - (k + j) ≤ m ∧ m < n - k)
                    (Finset.Ico (n - (k + j)) (n - k))
                    (fun m ↦ by simp only [Finset.mem_Ico]; omega)
                    (fun m ↦ |ζp m|)
                rw [hP]
                have hfib := Finset.sum_fiberwise_of_maps_to
                  (s := P) (t := Finset.Ico 1 n) (g := fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ))
                  (f := fun q : Fin n × Fin n × Fin n ↦ |ζp (q.2.2 : ℕ)|)
                  (fun q hp ↦ by
                    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                    rw [Finset.mem_Ico]; exact ⟨by omega, q.2.2.2⟩)
                rw [← hfib, Finset.mul_sum]
                refine Finset.sum_le_sum fun m hm ↦ ?_
                rw [Finset.mem_Ico] at hm
                have hval :
                    ∀ q ∈ P.filter (fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ) = m),
                      |ζp (q.2.2 : ℕ)| = |ζp m| := by
                  intro q hq; simp only [Finset.mem_filter] at hq; rw [hq.2]
                rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have hsub :
                    P.filter (fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ) = m) ⊆
                      Finset.image (fun p : Fin m × Fin (n - m) ↦
                        ((⟨n - m - (p.2 : ℕ) + (p.1 : ℕ), by omega⟩ : Fin n),
                          (⟨(p.2 : ℕ), by omega⟩ : Fin n),
                          (⟨m, hm.2⟩ : Fin n))) Finset.univ := by
                  intro q hq
                  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_image] at hq ⊢
                  rcases hq with ⟨⟨hj1, hkj, hlow, hhigh⟩, rfl⟩
                  refine ⟨(⟨(q.1 : ℕ) - (n - (q.2.2 : ℕ) - (q.2.1 : ℕ)), by omega⟩,
                    ⟨(q.2.1 : ℕ), by omega⟩), ?_⟩
                  refine Prod.ext (Fin.ext (by dsimp only; omega))
                    (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
                have hcard_le :
                    ((P.filter (fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ) = m)).card : ℝ) ≤
                      (m : ℝ) * ((n - m : ℕ) : ℝ) := by
                  have hc := Finset.card_le_card hsub
                  have himg :
                      (Finset.image (fun p : Fin m × Fin (n - m) ↦
                        ((⟨n - m - (p.2 : ℕ) + (p.1 : ℕ), by omega⟩ : Fin n),
                          (⟨(p.2 : ℕ), by omega⟩ : Fin n),
                          (⟨m, hm.2⟩ : Fin n))) Finset.univ).card ≤ m * (n - m) :=
                    (Finset.card_image_le).trans (by simp)
                  exact_mod_cast hc.trans himg
                have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n m)
                nlinarith [Nat.cast_nonneg (α := ℝ) m]
              have hm_count :
                  (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                    ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|) ≤
                  (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * |ζm m| := by
                let Q := Finset.univ.filter (fun q : Fin n × Fin n × Fin n ↦
                  1 ≤ (q.1 : ℕ) ∧ (q.2.1 : ℕ) < n - (q.1 : ℕ) ∧
                    (q.2.1 : ℕ) + 1 ≤ (q.2.2 : ℕ) ∧
                    (q.2.2 : ℕ) < (q.2.1 : ℕ) + (q.1 : ℕ) + 1)
                have hQ :
                    (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                      ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|) =
                    ∑ q ∈ Q, |ζm (q.2.2 : ℕ)| := by
                  rw [Finset.sum_filter, Fintype.sum_prod_type]
                  simp_rw [Fintype.sum_prod_type]
                  have hnest :
                      (∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
                        if 1 ≤ (j : ℕ) ∧ (k : ℕ) < n - (j : ℕ) ∧
                          (k : ℕ) + 1 ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) + (j : ℕ) + 1
                        then |ζm (m : ℕ)| else 0) =
                      ∑ j : Fin n, if 1 ≤ (j : ℕ) then
                        ∑ k : Fin n, if (k : ℕ) < n - (j : ℕ) then
                          ∑ m : Fin n,
                            if (k : ℕ) + 1 ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) + (j : ℕ) + 1
                            then |ζm (m : ℕ)| else 0
                        else 0
                      else 0 := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    by_cases hj1 : 1 ≤ (j : ℕ)
                    · simp only [hj1, true_and, ↓reduceIte]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      by_cases hk1 : (k : ℕ) < n - (j : ℕ)
                      · simp [hk1]
                      · simp [hk1]
                    · simp [hj1]
                  rw [hnest]
                  symm
                  refine (sum_fin_ite_eq n (fun j ↦ 1 ≤ j) (Finset.Ico 1 n)
                    (fun j ↦ by simp only [Finset.mem_Ico])
                    (fun j ↦ ∑ k : Fin n, if (k : ℕ) < n - j then
                      ∑ m : Fin n, if k + 1 ≤ (m : ℕ) ∧ (m : ℕ) < k + j + 1
                        then |ζm (m : ℕ)| else 0
                      else 0)).trans ?_
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  refine (sum_fin_ite_eq n (fun k ↦ k < n - j) (Finset.range (n - j))
                    (fun k ↦ by simp only [Finset.mem_range]; omega)
                    (fun k ↦ ∑ m : Fin n, if k + 1 ≤ (m : ℕ) ∧ (m : ℕ) < k + j + 1
                      then |ζm (m : ℕ)| else 0)).trans ?_
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  exact sum_fin_ite_eq n
                    (fun m ↦ k + 1 ≤ m ∧ m < k + j + 1)
                    (Finset.Ico (k + 1) (k + j + 1))
                    (fun m ↦ by
                      simp only [Finset.mem_Ico]
                      have hj' := Finset.mem_Ico.mp hj
                      have hk' := Finset.mem_range.mp hk
                      omega)
                    (fun m ↦ |ζm m|)
                rw [hQ]
                have hfib := Finset.sum_fiberwise_of_maps_to
                  (s := Q) (t := Finset.Ico 1 n) (g := fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ))
                  (f := fun q : Fin n × Fin n × Fin n ↦ |ζm (q.2.2 : ℕ)|)
                  (fun q hp ↦ by
                    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                    rcases hp with ⟨_, _, h3, _⟩
                    rw [Finset.mem_Ico]; exact ⟨by linarith, q.2.2.2⟩)
                rw [← hfib, Finset.mul_sum]
                refine Finset.sum_le_sum fun m hm ↦ ?_
                rw [Finset.mem_Ico] at hm
                have hval :
                    ∀ q ∈ Q.filter (fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ) = m),
                      |ζm (q.2.2 : ℕ)| = |ζm m| := by
                  intro q hq; simp only [Finset.mem_filter] at hq; rw [hq.2]
                rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have hsub :
                    Q.filter (fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ) = m) ⊆
                      Finset.image (fun p : Fin m × Fin (n - m) ↦
                        ((⟨m - (p.1 : ℕ) + (p.2 : ℕ), by omega⟩ : Fin n),
                          (⟨(p.1 : ℕ), by omega⟩ : Fin n),
                          (⟨m, hm.2⟩ : Fin n))) Finset.univ := by
                  intro q hq
                  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_image] at hq ⊢
                  rcases hq with ⟨⟨hj1, hkj, hlow, hhigh⟩, rfl⟩
                  refine ⟨(⟨(q.2.1 : ℕ), by omega⟩,
                    ⟨(q.1 : ℕ) - ((q.2.2 : ℕ) - (q.2.1 : ℕ)), by omega⟩), ?_⟩
                  refine Prod.ext (Fin.ext (by dsimp only; omega))
                    (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
                have hcard_le :
                    ((Q.filter (fun q : Fin n × Fin n × Fin n ↦ (q.2.2 : ℕ) = m)).card : ℝ) ≤
                      (m : ℝ) * ((n - m : ℕ) : ℝ) := by
                  have hc := Finset.card_le_card hsub
                  have himg :
                      (Finset.image (fun p : Fin m × Fin (n - m) ↦
                        ((⟨m - (p.1 : ℕ) + (p.2 : ℕ), by omega⟩ : Fin n),
                          (⟨(p.1 : ℕ), by omega⟩ : Fin n),
                          (⟨m, hm.2⟩ : Fin n))) Finset.univ).card ≤ m * (n - m) :=
                    (Finset.card_image_le).trans (by simp)
                  exact_mod_cast hc.trans himg
                have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n m)
                nlinarith [Nat.cast_nonneg (α := ℝ) m]
              simp_rw [Finset.sum_add_distrib]
              calc (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                      ∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) +
                    ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                      ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|
                  ≤ (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * |ζp m| +
                      (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * |ζm m| :=
                    add_le_add hp_count hm_count
                _ = (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|) := by
                    rw [← mul_add, ← Finset.sum_add_distrib]
                    refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
                    ring
            calc 2 * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                  (wcltFreqPartialSum n ζp ζm k - wcltFreqPartialSum n ζp ζm (k + j)) ^ 2
                ≤ 2 * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                    normζ * ((∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) +
                      ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
                    Finset.sum_le_sum fun k hk ↦ hfreq_term j hj k hk) zero_le_two
              _ = 2 * normζ * ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
                    ((∑ m ∈ Finset.Ico (n - (k + j)) (n - k), |ζp m|) +
                      ∑ m ∈ Finset.Ico (k + 1) (k + j + 1), |ζm m|) := by
                  simp_rw [← Finset.mul_sum]; ring
              _ ≤ 2 * normζ *
                    ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|)) :=
                  mul_le_mul_of_nonneg_left hdouble_count (by positivity)
              _ = ∑ m ∈ Finset.Ico 1 n,
                    2 * normζ * ((n : ℝ) * ((m : ℝ) * (|ζp m| + |ζm m|))) := by
                  simp_rw [Finset.mul_sum]
        have hΓ_sum_nonneg : 0 ≤ ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) :=
          Finset.sum_nonneg fun m hm ↦ mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (hΓp_nonneg m (Finset.mem_Ico.mp hm).1)
              (hΓm_nonneg m (Finset.mem_Ico.mp hm).1))
        calc 1 / ((n : ℝ) ^ 2) *
              (hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l₀ + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2 +
                ∑ l ∈ ({l₀} : Finset (DiagIdx n))ᶜ,
                  hsNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l + (wcltRateSum n Γp Γm : ℂ) • 1) ^ 2)
            ≤ 1 / ((n : ℝ) ^ 2) *
                (normΓ * (∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) +
                  (normΓ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) +
                    2 * normζ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|)))) :=
              mul_le_mul_of_nonneg_left (add_le_add hL0 hL_off) (by positivity)
          _ ≤ 1 / ((n : ℝ) ^ 2) *
                (2 * normΓ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) +
                  2 * normζ * ((n : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
              nlinarith
          _ = (2 * normΓ) * ((1 / (n : ℝ)) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m)) +
                (2 * normζ) * ((1 / (n : ℝ)) *
                  ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (|ζp m| + |ζm m|)) := by
              have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
              field_simp [hn_ne]
    have hdrift_tendsto :
        Filter.Tendsto
          (fun n : ℕ ↦
            normHsNorm (n ^ 2)
              (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
                (wcltRateSum n Γp Γm : ℂ) • 1))
          Filter.atTop (nhds 0) := by
        have hsqrt := hdrift_sq_tendsto.sqrt
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun n ↦ Real.sqrt_sq (normHsNorm_nonneg _ _)
    have htot := hCP_tendsto.add hdrift_tendsto
    rw [add_zero] at htot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htot
      (fun n ↦ normHsNorm_nonneg _ _) (fun n ↦ ?_)
    have hsplit_diff :
        stdSuperopMatrixFin n (wcltGenerator n Γp Γm ζp ζm) -
          stdSuperopMatrixFin n
            (circulantQMSGenerator n (grayCirculantCoeffReal t n) (wcltRateSum n Γp Γm)) =
        (stdSuperopMatrixFin n (cpToeplitzOp n t) -
          stdSuperopMatrixFin n (cpCirculantOp n (grayCirculantCoeffReal t n))) +
        (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm) +
          (wcltRateSum n Γp Γm : ℂ) • 1) := by
      rw [wcltGenerator_def,
        show circulantQMSGenerator n (grayCirculantCoeffReal t n) (wcltRateSum n Γp Γm) =
            cpCirculantOp n (grayCirculantCoeffReal t n) - (wcltRateSum n Γp Γm : ℂ) • 1 from by
          ext x; rfl,
        stdSuperopMatrixFin_add, stdSuperopMatrixFin_sub, stdSuperopMatrixFin_smul,
        stdSuperopMatrixFin_one]
      abel
    rw [hsplit_diff]
    exact normHsNorm_add_le _ _ _

end WCLTAsymptoticEquivalence

section SpectralDistributionCorollaries

private theorem tendsto_eigenvalue_moment_of_asymptoticallyEquivalent_dim {d : ℕ → ℕ}
    {A B : ∀ n : ℕ, Matrix (Fin (d n)) (Fin (d n)) ℂ}
    (hab : AsymptoticallyEquivalent A B) (s : ℕ) (hs : 1 ≤ s) {L : ℂ}
    (hconv : Filter.Tendsto
      (fun n : ℕ ↦ ((A n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum / (d n : ℂ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((B n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum / (d n : ℂ))
      Filter.atTop (nhds L) := by
  have htrA (n : ℕ) :
      ((A n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum = (A n ^ s).trace := by
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (A n).charpoly) (Polynomial.X ^ s : Polynomial ℂ)
    simpa [Polynomial.aeval_X_pow] using h.symm
  have htrB (n : ℕ) :
      ((B n).charpoly.roots.map (fun z : ℂ ↦ z ^ s)).sum = (B n ^ s).trace := by
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (B n).charpoly) (Polynomial.X ^ s : Polynomial ℂ)
    simpa [Polynomial.aeval_X_pow] using h.symm
  simp_rw [htrA] at hconv
  simp_rw [htrB]
  obtain ⟨⟨M, hM⟩, htend⟩ := hab
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ ((s : ℝ) * M ^ (s - 1)) * normHsNorm (d n) (A n - B n))
      Filter.atTop (nhds (((s : ℝ) * M ^ (s - 1)) * 0)) :=
    htend.const_mul _
  rw [mul_zero] at hconst
  have hdiff : Filter.Tendsto
      (fun n : ℕ ↦ (A n ^ s).trace / (d n : ℂ) - (B n ^ s).trace / (d n : ℂ))
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have htr : (A n ^ s).trace / (d n : ℂ) - (B n ^ s).trace / (d n : ℂ) =
        ((A n ^ s - B n ^ s).trace) / (d n : ℂ) := by
      rw [Matrix.trace_sub, sub_div]
    rw [htr, norm_div, Complex.norm_natCast]
    by_cases hd : 0 < d n
    · calc ‖(A n ^ s - B n ^ s).trace‖ / (d n : ℝ)
          ≤ normHsNorm (d n) (A n ^ s - B n ^ s) := norm_trace_div_le_normHsNorm hd _
        _ = hsNorm (A n ^ s - B n ^ s) / Real.sqrt (d n) := rfl
        _ ≤ ((s : ℝ) * M ^ (s - 1) * hsNorm (A n - B n)) / Real.sqrt (d n) :=
            div_le_div_of_nonneg_right
              (hsNorm_pow_sub_pow_le (A n) (B n) (hM n hn).1.le (hM n hn).2.le s hs)
              (Real.sqrt_nonneg _)
        _ = (s : ℝ) * M ^ (s - 1) * normHsNorm (d n) (A n - B n) := by
            rw [normHsNorm_def]; ring
    · have hd0 : d n = 0 := by omega
      simp [hd0, normHsNorm_def]
  have hsub := hconv.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  ring

/-- For $t \in \ell^1(\mathbb{Z})$ and any positive integer $s \ge 1$, if the normalized $s$-th
eigenvalue moments of $\Phi^{(n)}$ converge to $L$, then those of $\tilde{\Phi}^{(n)}$ also
converge to $L$. -/
theorem tendsto_eigenvalue_moment_cpToeplitzOp_cpCirculantOp {t : ℤ → ℝ}
    (ht : Summable (fun m : ℤ ↦ |t m|)) (s : ℕ) (hs : 1 ≤ s) {L : ℂ}
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((stdSuperopMatrixFin n (cpToeplitzOp n t)).charpoly.roots.map
        (fun z : ℂ ↦ z ^ s)).sum / ((n ^ 2 : ℕ) : ℂ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((stdSuperopMatrixFin n
        (cpCirculantOp n (grayCirculantCoeffReal t n))).charpoly.roots.map
        (fun z : ℂ ↦ z ^ s)).sum / ((n ^ 2 : ℕ) : ℂ))
      Filter.atTop (nhds L) :=
  tendsto_eigenvalue_moment_of_asymptoticallyEquivalent_dim
    (asymptoticallyEquivalent_cpToeplitzOp_cpCirculantOp ht) s hs hlim

/-- For $\Gamma, \zeta \in \ell^1(\mathbb{Z})$ with $\Gamma_m \ge 0$ and any positive integer
$s \ge 1$, if the normalized $s$-th eigenvalue moments of $\mathcal{L}_T^{(n)}$ converge to $L$,
then those of $\mathcal{L}_C^{(n)}$ also converge to $L$. -/
theorem tendsto_eigenvalue_moment_wcltGenerator_circulantQMSGenerator
    {Γ ζ : ℤ → ℝ} (hΓ_nonneg : ∀ m : ℤ, 0 ≤ Γ m)
    (hΓ_sum : Summable Γ) (hζ_sum : Summable (fun m : ℤ ↦ |ζ m|))
    (s : ℕ) (hs : 1 ≤ s) {L : ℂ}
    (hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((stdSuperopMatrixFin n
        (wcltGenerator n (fun m ↦ Γ (m : ℤ)) (fun m ↦ Γ (-(m : ℤ)))
          (fun m ↦ ζ (m : ℤ)) (fun m ↦ ζ (-(m : ℤ))))).charpoly.roots.map
        (fun z : ℂ ↦ z ^ s)).sum / ((n ^ 2 : ℕ) : ℂ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((stdSuperopMatrixFin n
        (circulantQMSGenerator n
          (grayCirculantCoeffReal
            (wcltDissipativeCoeff (fun m ↦ Γ (m : ℤ)) (fun m ↦ Γ (-(m : ℤ)))) n)
          (wcltRateSum n (fun m ↦ Γ (m : ℤ)) (fun m ↦ Γ (-(m : ℤ)))))).charpoly.roots.map
        (fun z : ℂ ↦ z ^ s)).sum / ((n ^ 2 : ℕ) : ℂ))
      Filter.atTop (nhds L) :=
  tendsto_eigenvalue_moment_of_asymptoticallyEquivalent_dim
    (asymptoticallyEquivalent_wcltGenerator_circulantQMSGenerator hΓ_nonneg hΓ_sum hζ_sum)
    s hs hlim

end SpectralDistributionCorollaries

end Papers.arxiv_2305_10514
end
