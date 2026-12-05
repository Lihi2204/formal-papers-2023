module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner, Eszter Gselmann,
   Aleksandra Świątczak, "Operator relations characterizing higher-order differential
   operators", arXiv:2309.03572, https://arxiv.org/abs/2309.03572. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03572.HigherOrderLeibniz

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Log-Bell Operators and Exact Characterization of Generalized Moment Sequences on $C(\Omega)$

This module formalizes Theorem 2 (`thm2`) of Fechner, Gselmann, and Świątczak
(`arXiv:2309.03572`), including an explicit counterexample to the paper's stated quadratic
constraint `\eqref{c}` and single-logarithm formula `\eqref{f}`, together with the complete
exact characterization of generalized moment sequences `(T α)_{|α| ≤ N}` on $C(\Omega, \mathbb{R})$
with $T_{\mathbf{0}} = \mathrm{id}$ via exponential Bell polynomials in $\ln |f(x)|$, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_03572.bellLogOp`: the continuous log-Bell operator
  $B_{\alpha, c}(f)(x) = f(x)\,\Phi_\alpha((c_\beta(x))_\beta, \ln |f(x)|)$ on
  $C(\Omega, \mathbb{R})$.
* `Papers.arxiv_2309_03572.bellLogOp_isGeneralizedMomentSeqOfOrder`: verification that every
  coefficient family $\{c_\alpha \in C(\Omega, \mathbb{R}) : 0 < |\alpha| \le N\}$ generates a
  generalized moment sequence of rank $r$ and order $N$ with $B_{\mathbf{0}, c} = \mathrm{id}$.
* `Papers.arxiv_2309_03572.thm2_counterexample_rank1_order2`: explicit counterexample for
  $r = 1$, $N = 2$, $\Omega = (0, 1)$ refuting Theorem 2's quadratic constraint `\eqref{c}` and
  single-logarithm formula `\eqref{f}`.
* `Papers.arxiv_2309_03572.thm2_repaired_iff`: complete, exact characterization of generalized
  moment sequences on $C(\Omega, \mathbb{R})$ with $T_{\mathbf{0}} = \mathrm{id}$ via `bellLogOp`,
  including uniqueness of the Bell coefficients $c_\alpha$ ($0 < |\alpha| \le N$).
* `Papers.arxiv_2309_03572.thm2_vanishing_quadratics_iff`: necessary and sufficient condition
  ($\sum_{\mathbf{0} \lneq \beta \lneq \alpha} \binom{\alpha}{\beta} c_\beta c_{\alpha-\beta} = 0$)
  under which `bellLogOp N c α` collapses to $T_\alpha(f)(x) = c_\alpha(x) f(x) \ln |f(x)|$.

## Source correspondence

* Section 2 (`main.tex`, lines 479–537): Theorem 2 (`thm2`,
  line 479) and equations `\eqref{moment_C}`, `\eqref{c}`, `\eqref{f}`.
-/

@[expose] public section

namespace Papers.arxiv_2309_03572

open scoped Topology

section BellOperators

private lemma continuous_bellGenPoly_pow_coeff {r N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (c : (Fin r → ℕ) → C(Ω, ℝ)) :
    ∀ (m : ℕ) (d : Fin r →₀ ℕ),
      Continuous fun x : Ω ↦ ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff d
  | 0, d => by
    simp only [pow_zero]
    exact continuous_const
  | m + 1, d => by
    simp_rw [pow_succ, MvPolynomial.coeff_mul]
    have hcont_sum : ∀ s : Finset ((Fin r →₀ ℕ) × (Fin r →₀ ℕ)),
        Continuous fun x : Ω ↦ ∑ pq ∈ s,
          ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff pq.1 *
            (bellGenPoly r N fun β ↦ c β x).coeff pq.2 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert pq s hnot ih =>
        have hfn : (fun x : Ω ↦ ∑ ab ∈ insert pq s,
            ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff ab.1 *
              (bellGenPoly r N fun β ↦ c β x).coeff ab.2) =
            (fun x : Ω ↦ ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff pq.1 *
              (bellGenPoly r N fun β ↦ c β x).coeff pq.2) +
            (fun x : Ω ↦ ∑ ab ∈ s,
              ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff ab.1 *
                (bellGenPoly r N fun β ↦ c β x).coeff ab.2) :=
          funext fun x ↦ Finset.sum_insert hnot
        rw [hfn]
        have hcoeff2 : Continuous fun x : Ω ↦ (bellGenPoly r N fun β ↦ c β x).coeff pq.2 := by
          simp only [bellGenPoly_def, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          have hfin : ∀ t : Finset (Fin r → ℕ),
              Continuous fun x : Ω ↦ ∑ β ∈ t,
                if multiIndexToFinsupp β = pq.2 then
                  c β x / (multiIndexFactorial β : ℝ) else 0 := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp [continuous_const]
            | @insert β t hβnot iht =>
              have hfn2 : (fun x : Ω ↦ ∑ γ ∈ insert β t,
                  if multiIndexToFinsupp γ = pq.2 then
                    c γ x / (multiIndexFactorial γ : ℝ) else 0) =
                  (fun x : Ω ↦ if multiIndexToFinsupp β = pq.2 then
                    c β x / (multiIndexFactorial β : ℝ) else 0) +
                  (fun x : Ω ↦ ∑ γ ∈ t,
                    if multiIndexToFinsupp γ = pq.2 then
                      c γ x / (multiIndexFactorial γ : ℝ) else 0) :=
                funext fun x ↦ Finset.sum_insert hβnot
              rw [hfn2]
              by_cases heq : multiIndexToFinsupp β = pq.2
              · simp only [heq, ↓reduceIte]
                exact ((c β).continuous.div_const _).add iht
              · simp only [heq, ↓reduceIte]
                exact continuous_const.add iht
          exact hfin (multiIndexPosIicN r N)
        exact ((continuous_bellGenPoly_pow_coeff c m pq.1).mul hcoeff2).add ih
    exact hcont_sum (Finset.antidiagonal d)

/-- **Continuous log-Bell operator**
$B_{\alpha, c}(f)(x) = f(x)\,\Phi_\alpha((c_\beta(x))_\beta, \ln |f(x)|)$
(extended continuously by $0$ at $f(x) = 0$) on $C(\Omega, \mathbb{R})$. -/
noncomputable def bellLogOp {r : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) (c : (Fin r → ℕ) → C(Ω, ℝ)) (α : Fin r → ℕ) (f : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun x ↦ ∑ m ∈ Finset.range (N + 1),
      (((multiIndexFactorial α : ℝ) / (m.factorial : ℝ)) *
        ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α)) *
        realLogPow m (f x), by
    have hcont : ∀ K : ℕ, Continuous fun x : Ω ↦ ∑ m ∈ Finset.range K,
        (((multiIndexFactorial α : ℝ) / (m.factorial : ℝ)) *
          ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α)) *
          realLogPow m (f x) := by
      intro K
      induction K with
      | zero => simp [continuous_const]
      | succ k ih =>
        have hfn : (fun x : Ω ↦ ∑ m ∈ Finset.range (k + 1),
            (((multiIndexFactorial α : ℝ) / (m.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α)) *
              realLogPow m (f x)) =
            (fun x : Ω ↦ ∑ m ∈ Finset.range k,
              (((multiIndexFactorial α : ℝ) / (m.factorial : ℝ)) *
                ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α)) *
                realLogPow m (f x)) +
            (fun x : Ω ↦ (((multiIndexFactorial α : ℝ) / (k.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c β x) ^ k).coeff (multiIndexToFinsupp α)) *
              realLogPow k (f x)) :=
          funext fun x ↦ Finset.sum_range_succ _ _
        rw [hfn]
        exact ih.add ((continuous_const.mul
          (continuous_bellGenPoly_pow_coeff c k (multiIndexToFinsupp α))).mul
          ((continuous_realLogPow k).comp f.continuous))
    exact hcont (N + 1)⟩

theorem bellLogOp_apply_of_eq_zero {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) (c : (Fin r → ℕ) → C(Ω, ℝ)) (α : Fin r → ℕ) (f : C(Ω, ℝ)) {x : Ω} (hfx : f x = 0) :
    bellLogOp N c α f x = 0 := by
  simp [bellLogOp, hfx]

theorem bellLogOp_apply_of_ne_zero {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) (c : (Fin r → ℕ) → C(Ω, ℝ)) (α : Fin r → ℕ) (f : C(Ω, ℝ)) {x : Ω} (hfx : f x ≠ 0) :
    bellLogOp N c α f x = f x * bellPoly r N (fun β ↦ c β x) α (Real.log |f x|) := by
  rw [bellPoly_def]
  simp only [bellLogOp, ContinuousMap.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [realLogPow_def]
  simp only [hfx, ↓reduceIte]
  ring

@[simp]
theorem bellLogOp_zero {r : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) (c : (Fin r → ℕ) → C(Ω, ℝ)) (f : C(Ω, ℝ)) :
    bellLogOp N c 0 f = f := by
  ext x
  by_cases hfx : f x = 0
  · rw [bellLogOp_apply_of_eq_zero N c 0 f hfx, hfx]
  · rw [bellLogOp_apply_of_ne_zero N c 0 f hfx, bellPoly_zero, mul_one]

/-- Every coefficient family $\{c_\alpha \in C(\Omega, \mathbb{R}) : 0 < |\alpha| \le N\}$
generates a generalized moment sequence `(bellLogOp N c α)_{|α| ≤ N}` on $C(\Omega, \mathbb{R})$
with `bellLogOp N c 0 = id`. -/
theorem bellLogOp_isGeneralizedMomentSeqOfOrder {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) (c : (Fin r → ℕ) → C(Ω, ℝ)) :
    IsGeneralizedMomentSeqOfOrder r N (bellLogOp N c) := by
  intro α hαN f g
  ext x
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_mul, ContinuousMap.coe_nsmul,
    Finset.sum_apply, Pi.smul_apply, Pi.mul_apply]
  simp only [nsmul_eq_mul]
  by_cases hfx : f x = 0
  · have hfgx : (f * g) x = 0 := by simp [hfx]
    rw [bellLogOp_apply_of_eq_zero N c α (f * g) hfgx]
    symm
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [bellLogOp_apply_of_eq_zero N c β f hfx]
    ring
  by_cases hgx : g x = 0
  · have hfgx : (f * g) x = 0 := by simp [hgx]
    rw [bellLogOp_apply_of_eq_zero N c α (f * g) hfgx]
    symm
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [bellLogOp_apply_of_eq_zero N c (α - β) g hgx]
    ring
  have hfgx : (f * g) x ≠ 0 := mul_ne_zero hfx hgx
  rw [bellLogOp_apply_of_ne_zero N c α (f * g) hfgx]
  have hlog : Real.log |(f * g) x| = Real.log |f x| + Real.log |g x| := by
    simp only [ContinuousMap.mul_apply, abs_mul]
    exact Real.log_mul (abs_ne_zero.mpr hfx) (abs_ne_zero.mpr hgx)
  rw [hlog, bellPoly_add (fun β ↦ c β x) hαN, ContinuousMap.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [bellLogOp_apply_of_ne_zero N c β f hfx, bellLogOp_apply_of_ne_zero N c (α - β) g hgx]
  ring

private lemma bellLogOp_congr_le_self {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) {c₁ c₂ : (Fin r → ℕ) → C(Ω, ℝ)} {α : Fin r → ℕ}
    (hαN : multiIndexHeight α ≤ N)
    (hself : c₁ α = c₂ α)
    (hlt : ∀ β : Fin r → ℕ, β ≠ 0 → multiIndexHeight β < multiIndexHeight α → c₁ β = c₂ β) :
    bellLogOp N c₁ α = bellLogOp N c₂ α := by
  by_cases hα0 : α = 0
  · subst hα0
    ext f; simp
  · ext f x
    by_cases hfx : f x = 0
    · rw [bellLogOp_apply_of_eq_zero N c₁ α f hfx, bellLogOp_apply_of_eq_zero N c₂ α f hfx]
    · rw [bellLogOp_apply_of_ne_zero N c₁ α f hfx, bellLogOp_apply_of_ne_zero N c₂ α f hfx,
        bellPoly_split_linear (fun β ↦ c₁ β x) hα0 hαN,
        bellPoly_split_linear (fun β ↦ c₂ β x) hα0 hαN]
      have hrem :
          ∑ m ∈ Finset.Icc 2 N,
            ((Real.log |f x|) ^ m / (m.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c₁ β x) ^ m).coeff (multiIndexToFinsupp α) =
          ∑ m ∈ Finset.Icc 2 N,
            ((Real.log |f x|) ^ m / (m.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c₂ β x) ^ m).coeff (multiIndexToFinsupp α) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        refine bellGenPoly_pow_coeff_congr (fun β hβ0 hβlt ↦ ?_) m (Finset.mem_Icc.mp hm).1
        rw [hlt β hβ0 hβlt]
      rw [hself, hrem]

private lemma bellLogOp_update_self {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (N : ℕ) (c : (Fin r → ℕ) → C(Ω, ℝ)) (cα : C(Ω, ℝ)) {α : Fin r → ℕ}
    (hα0 : α ≠ 0) (hαN : multiIndexHeight α ≤ N) (h0 : c α = 0)
    (f : C(Ω, ℝ)) (x : Ω) :
    bellLogOp N (Function.update c α cα) α f x =
      bellLogOp N c α f x + cα x * f x * Real.log |f x| := by
  by_cases hfx : f x = 0
  · simp [bellLogOp_apply_of_eq_zero, hfx]
  · rw [bellLogOp_apply_of_ne_zero N (Function.update c α cα) α f hfx,
      bellLogOp_apply_of_ne_zero N c α f hfx,
      bellPoly_split_linear (fun β ↦ Function.update c α cα β x) hα0 hαN,
      bellPoly_split_linear (fun β ↦ c β x) hα0 hαN]
    have hrem :
        ∑ m ∈ Finset.Icc 2 N,
          ((Real.log |f x|) ^ m / (m.factorial : ℝ)) *
            ((bellGenPoly r N fun β ↦ Function.update c α cα β x) ^ m).coeff
              (multiIndexToFinsupp α) =
        ∑ m ∈ Finset.Icc 2 N,
          ((Real.log |f x|) ^ m / (m.factorial : ℝ)) *
            ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      congr 1
      refine bellGenPoly_pow_coeff_congr (fun β _ hβlt ↦ ?_) m (Finset.mem_Icc.mp hm).1
      have hne : β ≠ α := fun h ↦ by subst h; omega
      simp [Function.update, hne]
    rw [hrem]
    simp only [Function.update_self, h0, ContinuousMap.zero_apply, zero_mul, zero_add]
    ring

end BellOperators

section Theorem2

private lemma multiIndex_sub_ne_zero_of_lt {r : ℕ} {α β : Fin r → ℕ} (h : β < α) :
    α - β ≠ 0 := by
  intro heq
  have hle : α ≤ β := fun i ↦ Nat.sub_eq_zero_iff_le.mp (congr_fun heq i)
  exact not_le_of_gt h hle

/-- **Counterexample to Theorem 2 (`thm2`, equations `\eqref{c}` and `\eqref{f}`)**:
For $r = 1$, $N = 2$, and $\Omega = (0, 1)$, the sequence
$T_{(0)}(f) = f$, $T_{(1)}(f)(x) = f(x)\ln |f(x)|$, $T_{(2)}(f)(x) = f(x)(\ln |f(x)|)^2$
is a generalized moment sequence of rank $1$ and order $2$ on $C(\Omega, \mathbb{R})$ with
$T_{\mathbf{0}} = \mathrm{id}$, yet there is **no** family
$\{c_\alpha \in C(\Omega, \mathbb{R}) : 0 < |\alpha| \le 2\}$ satisfying both `\eqref{c}`
($\sum_{0 < \beta < \alpha} \binom{\alpha}{\beta} c_\beta(x) c_{\alpha - \beta}(x) = 0$) and
`\eqref{f}` ($T_\alpha(f)(x) = c_\alpha(x) f(x) \ln |f(x)|$). -/
theorem thm2_counterexample_rank1_order2 :
    let T : (Fin 1 → ℕ) → C(unitIntervalOpen, ℝ) → C(unitIntervalOpen, ℝ) :=
      fun α f ↦ ⟨fun x ↦ realLogPow (α 0) (f x), (continuous_realLogPow (α 0)).comp f.continuous⟩
    (∀ f : C(unitIntervalOpen, ℝ), T 0 f = f) ∧
      IsGeneralizedMomentSeqOfOrder 1 2 T ∧
      ¬ ∃ c : (Fin 1 → ℕ) → C(unitIntervalOpen, ℝ),
        (∀ (α : Fin 1 → ℕ), α ≠ 0 → multiIndexHeight α ≤ 2 → ∀ x : unitIntervalOpen,
          ∑ β ∈ multiIndexIoo α,
            (multiIndexBinom α β : ℝ) * c β x * c (α - β) x = 0) ∧
        (∀ (α : Fin 1 → ℕ), α ≠ 0 → multiIndexHeight α ≤ 2 →
          ∀ (f : C(unitIntervalOpen, ℝ)) (x : unitIntervalOpen),
            T α f x = c α x * f x * Real.log |f x|) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro f
    ext x
    simp
  · rw [isGeneralizedMomentSeqOfOrder_one_iff]
    intro k _ f g
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.mul_apply, ContinuousMap.coe_sum,
      ContinuousMap.coe_nsmul, Finset.sum_apply, Pi.smul_apply]
    exact realLogPow_mul k (f x) (g x)
  · rintro ⟨c, hc_quad, hc_form⟩
    let α₁ : Fin 1 → ℕ := fun _ ↦ 1
    let α₂ : Fin 1 → ℕ := fun _ ↦ 2
    have hα₁0 : α₁ ≠ 0 := by intro h; exact absurd (congr_fun h 0) (by decide)
    have hα₂0 : α₂ ≠ 0 := by intro h; exact absurd (congr_fun h 0) (by decide)
    have hα₁N : multiIndexHeight α₁ ≤ 2 := by
      rw [multiIndexHeight_def]
      simp [α₁]
    have hα₂N : multiIndexHeight α₂ ≤ 2 := by
      rw [multiIndexHeight_def]
      simp [α₂]
    have hq := hc_quad α₂ hα₂0 hα₂N unitIntervalMidpoint
    have hioo : multiIndexIoo α₂ = {α₁} := by
      ext β
      simp only [mem_multiIndexIoo, Finset.mem_singleton, Pi.lt_def, Pi.le_def,
        Pi.zero_apply, Fin.forall_fin_one, Fin.exists_fin_one, α₂, α₁, funext_iff]
      omega
    rw [hioo, Finset.sum_singleton] at hq
    have hbin : multiIndexBinom α₂ α₁ = 2 := by
      rw [multiIndexBinom_def]
      simp [α₂, α₁]
    have hsub : α₂ - α₁ = α₁ := by ext i; fin_cases i; rfl
    rw [hbin, hsub] at hq
    push_cast at hq
    have hc1_zero : c α₁ unitIntervalMidpoint = 0 := by
      have hsq : c α₁ unitIntervalMidpoint ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hf1 := hc_form α₁ hα₁0 hα₁N (ContinuousMap.const unitIntervalOpen (Real.exp 1))
      unitIntervalMidpoint
    simp only [ContinuousMap.coe_mk] at hf1
    rw [realLogPow_def] at hf1
    simp only [ContinuousMap.const_apply, α₁,
      Real.exp_ne_zero, ↓reduceIte, pow_one, abs_of_pos (Real.exp_pos 1), Real.log_exp,
      hc1_zero, zero_mul] at hf1
    simp at hf1

/-- **Complete, exact characterization of generalized moment sequences on $C(\Omega, \mathbb{R})$
with $T_{\mathbf{0}} = \mathrm{id}$ (repaired Theorem 2)**:
Let $r \ge 1$, $N \ge 1$, and $\Omega \subset \mathbb{R}^r$ be an open subset (in particular, a
domain). A family $T_\alpha : C(\Omega, \mathbb{R}) \to C(\Omega, \mathbb{R})$ ($|\alpha| \le N$)
with $T_{\mathbf{0}} = \mathrm{id}$ is a generalized moment sequence of rank $r$ and order $N$ if
and only if there exists a family $\{c_\alpha \in C(\Omega, \mathbb{R}) : 0 < |\alpha| \le N\}$
such that
$$T_\alpha(f)(x) = f(x)\,\Phi_\alpha\!\left((c_\beta(x))_{0 < |\beta| \le N},\, \ln |f(x)|\right)$$
(i.e., $T_\alpha = \mathrm{bellLogOp}\ N\ c\ \alpha$) for every $0 < |\alpha| \le N$, where
$\Phi_\alpha$ is the exponential Bell polynomial. Moreover, the functions $c_\alpha$ for
$0 < |\alpha| \le N$ are uniquely determined. -/
theorem thm2_repaired_iff {r : ℕ} (hr : 0 < r) (N : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T : (Fin r → ℕ) → C(Ω, ℝ) → C(Ω, ℝ))
    (hT0 : ∀ f : C(Ω, ℝ), T 0 f = f) :
    IsGeneralizedMomentSeqOfOrder r N T ↔
      ∃ c : (Fin r → ℕ) → C(Ω, ℝ),
        (∀ (α : Fin r → ℕ), multiIndexHeight α ≤ N → T α = bellLogOp N c α) ∧
        (∀ c' : (Fin r → ℕ) → C(Ω, ℝ),
          (∀ (α : Fin r → ℕ), multiIndexHeight α ≤ N → T α = bellLogOp N c' α) →
          ∀ (α : Fin r → ℕ), α ≠ 0 → multiIndexHeight α ≤ N → c' α = c α) := by
  constructor
  · intro hT
    have hstep : ∀ k : ℕ, ∃ c : (Fin r → ℕ) → C(Ω, ℝ),
        (∀ (α : Fin r → ℕ), multiIndexHeight α ≤ min k N → T α = bellLogOp N c α) ∧
        (∀ (α : Fin r → ℕ), min k N < multiIndexHeight α → c α = 0) := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun _ ↦ 0, fun α hα ↦ ?_, fun _ _ ↦ rfl⟩
        have hα0 : α = 0 := multiIndexHeight_eq_zero_iff.mp (by omega)
        subst hα0
        ext f
        rw [hT0, bellLogOp_zero]
      | succ k ih =>
        obtain ⟨cPrev, hcPrev_eq, hcPrev_zero⟩ := ih
        by_cases hkN : k < N
        · have hex_level : ∀ α : Fin r → ℕ, multiIndexHeight α = k + 1 →
              ∃ cα : C(Ω, ℝ), ∀ (f : C(Ω, ℝ)) (x : Ω),
                (T α f - bellLogOp N cPrev α f) x = cα x * f x * Real.log |f x| := by
            intro α hαk
            have hα0 : α ≠ 0 := multiIndexHeight_pos_iff.mp (by omega)
            have hαN : multiIndexHeight α ≤ N := by omega
            let D : C(Ω, ℝ) → C(Ω, ℝ) := fun f ↦ T α f - bellLogOp N cPrev α f
            have hD : IsLeibnizOp Ω D := by
              intro f g
              have hT_mul := hT α hαN f g
              have hB_mul := bellLogOp_isGeneralizedMomentSeqOfOrder N cPrev α hαN f g
              rw [sum_multiIndexIic_split_endpoints hα0] at hT_mul hB_mul
              simp only [multiIndexBinom_zero_right, multiIndex_sub_zero, multiIndexBinom_self,
                multiIndex_sub_self, one_smul, hT0, bellLogOp_zero] at hT_mul hB_mul
              have hmid :
                  ∑ β ∈ multiIndexIoo α,
                    multiIndexBinom α β • (T β f * T (α - β) g) =
                  ∑ β ∈ multiIndexIoo α,
                    multiIndexBinom α β •
                      (bellLogOp N cPrev β f * bellLogOp N cPrev (α - β) g) := by
                refine Finset.sum_congr rfl fun β hβ ↦ ?_
                obtain ⟨h0β, hβα⟩ := mem_multiIndexIoo.mp hβ
                have hβ_lt : multiIndexHeight β < k + 1 := hαk ▸ multiIndexHeight_lt_of_lt hβα
                have hsub_lt : multiIndexHeight (α - β) < k + 1 := by
                  rw [multiIndexHeight_sub hβα.le]
                  have hβpos := multiIndexHeight_pos_iff.mpr h0β.ne'
                  omega
                rw [hcPrev_eq β (by omega), hcPrev_eq (α - β) (by omega)]
              ext x
              have h1 := DFunLike.congr_fun hT_mul x
              have h2 := DFunLike.congr_fun hB_mul x
              rw [hmid] at h1
              simp only [D, ContinuousMap.sub_apply, ContinuousMap.add_apply,
                ContinuousMap.mul_apply] at h1 h2 ⊢
              linear_combination h1 - h2
            exact (leibnizOp_iff_exists_continuous_log hr Ω D).mp hD
          let cNext : (Fin r → ℕ) → C(Ω, ℝ) := fun α ↦
            if h : multiIndexHeight α = k + 1 then Classical.choose (hex_level α h) else cPrev α
          have hcNext_self : ∀ α : Fin r → ℕ, (h : multiIndexHeight α = k + 1) →
              cNext α = Classical.choose (hex_level α h) := fun α h ↦ by
            simp only [cNext, h, ↓reduceDIte]
          have hcNext_ne : ∀ α : Fin r → ℕ, multiIndexHeight α ≠ k + 1 →
              cNext α = cPrev α := fun α h ↦ by
            simp only [cNext, h, ↓reduceDIte]
          refine ⟨cNext, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
          · by_cases hα_eq : multiIndexHeight α = k + 1
            · have hα0 : α ≠ 0 := multiIndexHeight_pos_iff.mp (by omega)
              have hαN : multiIndexHeight α ≤ N := by omega
              have hprev_eq : bellLogOp N cPrev α =
                  bellLogOp N (Function.update cNext α 0) α := by
                refine bellLogOp_congr_le_self N hαN ?_ (fun β _ hβlt ↦ ?_)
                · rw [Function.update_self, hcPrev_zero α (by omega)]
                · have hne : β ≠ α := fun h ↦ by subst h; omega
                  simp [Function.update, hne, hcNext_ne β (by omega)]
              have hupd : Function.update (Function.update cNext α 0) α (cNext α) = cNext := by
                ext β; by_cases h : β = α <;> simp [Function.update, h]
              ext f x
              have hspec := Classical.choose_spec (hex_level α hα_eq) f x
              have hself : Classical.choose (hex_level α hα_eq) = cNext α :=
                (hcNext_self α hα_eq).symm
              rw [hself] at hspec
              simp only [ContinuousMap.sub_apply] at hspec
              rw [← hupd, bellLogOp_update_self N (Function.update cNext α 0) (cNext α)
                hα0 hαN (Function.update_self ..) f x, ← hprev_eq]
              linarith
            · have hle_k : multiIndexHeight α ≤ min k N := by omega
              have hαN : multiIndexHeight α ≤ N := by omega
              have hcongr : bellLogOp N cPrev α = bellLogOp N cNext α := by
                refine bellLogOp_congr_le_self N hαN
                  (hcNext_ne α (by omega)).symm (fun β _ hβlt ↦ ?_)
                rw [hcNext_ne β (by omega)]
              rw [← hcongr, hcPrev_eq α hle_k]
          · rw [hcNext_ne α (by omega), hcPrev_zero α (by omega)]
        · refine ⟨cPrev, fun α hα ↦ hcPrev_eq α (by omega), fun α hα ↦ hcPrev_zero α (by omega)⟩
    obtain ⟨c, hc_eq, _⟩ := hstep N
    refine ⟨c, fun α hαN ↦ hc_eq α (by simpa using hαN), ?_⟩
    intro c' hc'
    suffices H : ∀ k : ℕ, ∀ α : Fin r → ℕ,
        multiIndexHeight α = k → α ≠ 0 → multiIndexHeight α ≤ N → c' α = c α from
      fun α hα0 hαN ↦ H (multiIndexHeight α) α rfl hα0 hαN
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hαk hα0 hαN
      have hbell_eq : bellLogOp N c' α = bellLogOp N c α := by
        rw [← hc' α hαN, ← hc_eq α (by simpa using hαN)]
      let fExp : C(Ω, ℝ) := ContinuousMap.const Ω (Real.exp 1)
      ext x
      have hx := DFunLike.congr_fun (congr_arg (fun G ↦ G fExp) hbell_eq) x
      have hfExp_ne : fExp x ≠ 0 := Real.exp_ne_zero 1
      rw [bellLogOp_apply_of_ne_zero N c' α fExp hfExp_ne,
        bellLogOp_apply_of_ne_zero N c α fExp hfExp_ne,
        bellPoly_split_linear (fun β ↦ c' β x) hα0 hαN,
        bellPoly_split_linear (fun β ↦ c β x) hα0 hαN] at hx
      have hrem :
          ∑ m ∈ Finset.Icc 2 N,
            ((Real.log |fExp x|) ^ m / (m.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c' β x) ^ m).coeff (multiIndexToFinsupp α) =
          ∑ m ∈ Finset.Icc 2 N,
            ((Real.log |fExp x|) ^ m / (m.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        refine bellGenPoly_pow_coeff_congr (fun β hβ0 hβlt ↦ ?_) m (Finset.mem_Icc.mp hm).1
        have hβN : multiIndexHeight β ≤ N := by omega
        have hcβ := ih (multiIndexHeight β) (hαk ▸ hβlt) β rfl hβ0 hβN
        exact DFunLike.congr_fun hcβ x
      rw [hrem] at hx
      have hlog1 : Real.log |fExp x| = 1 := by
        simp [fExp, abs_of_pos (Real.exp_pos 1)]
      rw [hlog1] at hx
      have hsub : fExp x * (c' α x - c α x) = 0 := by linear_combination hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hfExp_ne)
  · rintro ⟨c, hc, _⟩ α hαN f g
    by_cases hα0 : α = 0
    · subst hα0
      simp [hT0]
    · have hmom := bellLogOp_isGeneralizedMomentSeqOfOrder N c α hαN f g
      rw [hc α hαN, hmom]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβα : β ≤ α := mem_multiIndexIic.mp hβ
      have hβN : multiIndexHeight β ≤ N := le_trans (multiIndexHeight_le_of_le hβα) hαN
      have hsubN : multiIndexHeight (α - β) ≤ N := by
        rw [multiIndexHeight_sub hβα]
        exact le_trans (Nat.sub_le _ _) hαN
      rw [hc β hβN, hc (α - β) hsubN]

/-- **Exact characterization of when Theorem 2's single-logarithm formula holds**:
For a generalized moment sequence `(T α)_{|α| ≤ N}` on $C(\Omega, \mathbb{R})$ with
$T_{\mathbf{0}} = \mathrm{id}$ and Bell coefficient family
$\{c_\alpha \in C(\Omega, \mathbb{R}) : 0 < |\alpha| \le N\}$, the single-logarithm formula
$$T_\alpha(f)(x) = c_\alpha(x) f(x) \ln |f(x)| \qquad (0 < |\alpha| \le N)$$
holds if and only if the quadratic compatibility equations `\eqref{c}` hold:
$$\sum_{\mathbf{0} \lneq \beta \lneq \alpha}
  \binom{\alpha}{\beta} c_\beta(x) c_{\alpha - \beta}(x) = 0
  \qquad (0 < |\alpha| \le N,\ x \in \Omega).$$ -/
theorem thm2_vanishing_quadratics_iff (N : ℕ) {r : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T : (Fin r → ℕ) → C(Ω, ℝ) → C(Ω, ℝ))
    (hT0 : ∀ f : C(Ω, ℝ), T 0 f = f)
    (hT : IsGeneralizedMomentSeqOfOrder r N T)
    (c : (Fin r → ℕ) → C(Ω, ℝ))
    (hc : ∀ (α : Fin r → ℕ), multiIndexHeight α ≤ N → T α = bellLogOp N c α) :
    (∀ (α : Fin r → ℕ), α ≠ 0 → multiIndexHeight α ≤ N →
      ∀ (f : C(Ω, ℝ)) (x : Ω), T α f x = c α x * f x * Real.log |f x|) ↔
    (∀ (α : Fin r → ℕ), α ≠ 0 → multiIndexHeight α ≤ N → ∀ x : Ω,
      ∑ β ∈ multiIndexIoo α,
        (multiIndexBinom α β : ℝ) * c β x * c (α - β) x = 0) := by
  constructor
  · intro hform α hα0 hαN x
    let fExp : C(Ω, ℝ) := ContinuousMap.const Ω (Real.exp 1)
    have hmul := DFunLike.congr_fun (hT α hαN fExp fExp) x
    rw [sum_multiIndexIic_split_endpoints hα0] at hmul
    simp only [multiIndexBinom_zero_right, multiIndex_sub_zero, multiIndexBinom_self,
      multiIndex_sub_self, one_smul, hT0, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.coe_sum, ContinuousMap.coe_nsmul, Finset.sum_apply, Pi.smul_apply] at hmul
    simp only [nsmul_eq_mul] at hmul
    have hprod : fExp * fExp = ContinuousMap.const Ω (Real.exp 2) := by
      ext y; simp [fExp, ← Real.exp_add]; ring_nf
    rw [hprod, hform α hα0 hαN (ContinuousMap.const Ω (Real.exp 2)) x,
      hform α hα0 hαN fExp x] at hmul
    simp only [fExp, ContinuousMap.const_apply, abs_of_pos (Real.exp_pos _), Real.log_exp] at hmul
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; ring_nf
    have hmid :
        ∑ β ∈ multiIndexIoo α,
          (multiIndexBinom α β : ℝ) * (T β fExp x * T (α - β) fExp x) =
        (Real.exp 1 * Real.exp 1) *
          ∑ β ∈ multiIndexIoo α,
            (multiIndexBinom α β : ℝ) * c β x * c (α - β) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      obtain ⟨h0β, hβα⟩ := mem_multiIndexIoo.mp hβ
      have hβN : multiIndexHeight β ≤ N := le_trans (multiIndexHeight_le_of_le hβα.le) hαN
      have hsubN : multiIndexHeight (α - β) ≤ N := by
        rw [multiIndexHeight_sub hβα.le]
        exact le_trans (Nat.sub_le _ _) hαN
      rw [hform β h0β.ne' hβN fExp x,
        hform (α - β) (multiIndex_sub_ne_zero_of_lt hβα) hsubN fExp x]
      simp only [fExp, ContinuousMap.const_apply, abs_of_pos (Real.exp_pos 1), Real.log_exp]
      ring
    dsimp only [fExp] at hmid
    rw [hmid, hexp2] at hmul
    have h1 : (Real.exp 1 * Real.exp 1) *
        ∑ β ∈ multiIndexIoo α, (multiIndexBinom α β : ℝ) * c β x * c (α - β) x = 0 := by
      linear_combination -hmul
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (Real.exp_ne_zero 1) (Real.exp_ne_zero 1))
  · intro hquad
    have hsq_zero : ∀ (x : Ω) (β : Fin r → ℕ), multiIndexHeight β ≤ N →
        ((bellGenPoly r N fun γ ↦ c γ x) ^ 2).coeff (multiIndexToFinsupp β) = 0 := by
      intro x β hβN
      rw [sq, coeff_mul_multiIndexToFinsupp]
      by_cases hβ0 : β = 0
      · subst hβ0
        simp [bellGenPoly_coeff_multiIndexToFinsupp]
      · rw [sum_multiIndexIic_split_endpoints hβ0]
        simp only [bellGenPoly_coeff_multiIndexToFinsupp, mem_multiIndexPosIicN, ne_eq,
          not_true_eq_false, false_and, ↓reduceIte, multiIndex_sub_self, zero_mul, mul_zero,
          zero_add, add_zero]
        have hq := hquad β hβ0 hβN x
        have hfac_ne : (multiIndexFactorial β : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (multiIndexFactorial_pos β).ne'
        have hsum_eq :
            ∑ γ ∈ multiIndexIoo β,
              (if γ ≠ 0 ∧ multiIndexHeight γ ≤ N then
                c γ x / (multiIndexFactorial γ : ℝ) else 0) *
              (if β - γ ≠ 0 ∧ multiIndexHeight (β - γ) ≤ N then
                c (β - γ) x / (multiIndexFactorial (β - γ) : ℝ) else 0) =
            (∑ γ ∈ multiIndexIoo β,
              (multiIndexBinom β γ : ℝ) * c γ x * c (β - γ) x) /
              (multiIndexFactorial β : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          obtain ⟨h0γ, hγβ⟩ := mem_multiIndexIoo.mp hγ
          have hγN : multiIndexHeight γ ≤ N := le_trans (multiIndexHeight_le_of_le hγβ.le) hβN
          have hsub0 : β - γ ≠ 0 := multiIndex_sub_ne_zero_of_lt hγβ
          have hsubN : multiIndexHeight (β - γ) ≤ N := by
            rw [multiIndexHeight_sub hγβ.le]
            exact le_trans (Nat.sub_le _ _) hβN
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0γ.ne', hγN⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsub0, hsubN⟩ h]
          have hfac_mul : (multiIndexFactorial β : ℝ) =
              (multiIndexBinom β γ : ℝ) * (multiIndexFactorial γ : ℝ) *
                (multiIndexFactorial (β - γ) : ℝ) := by
            exact_mod_cast (multiIndexBinom_mul_factorial hγβ.le).symm
          have hg_ne : (multiIndexFactorial γ : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (multiIndexFactorial_pos γ).ne'
          have hs_ne : (multiIndexFactorial (β - γ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (multiIndexFactorial_pos (β - γ)).ne'
          have hb_ne : (multiIndexBinom β γ : ℝ) ≠ 0 :=
            fun h ↦ hfac_ne (by rw [hfac_mul, h, zero_mul, zero_mul])
          rw [hfac_mul]
          field_simp
        rw [hsum_eq, hq, zero_div]
    have hpow_zero : ∀ (x : Ω) (m : ℕ), 2 ≤ m → ∀ (β : Fin r → ℕ), multiIndexHeight β ≤ N →
        ((bellGenPoly r N fun γ ↦ c γ x) ^ m).coeff (multiIndexToFinsupp β) = 0 := by
      intro x m hm β hβN
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [pow_add, coeff_mul_multiIndexToFinsupp]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hγβ : γ ≤ β := mem_multiIndexIic.mp hγ
      have hγN : multiIndexHeight γ ≤ N := le_trans (multiIndexHeight_le_of_le hγβ) hβN
      rw [hsq_zero x γ hγN, zero_mul]
    intro α hα0 hαN f x
    rw [hc α hαN]
    by_cases hfx : f x = 0
    · simp [bellLogOp_apply_of_eq_zero, hfx]
    · rw [bellLogOp_apply_of_ne_zero N c α f hfx,
        bellPoly_split_linear (fun β ↦ c β x) hα0 hαN]
      have hrem0 :
          ∑ m ∈ Finset.Icc 2 N,
            ((Real.log |f x|) ^ m / (m.factorial : ℝ)) *
              ((bellGenPoly r N fun β ↦ c β x) ^ m).coeff (multiIndexToFinsupp α) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [hpow_zero x m (Finset.mem_Icc.mp hm).1 α hαN, mul_zero]
      rw [hrem0, mul_zero, add_zero]
      ring

end Theorem2

end Papers.arxiv_2309_03572
