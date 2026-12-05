module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyriere, Fengxia Liu, Zhiyong
   Zheng, Zixian Gong, "Public key cryptosystems based on Iterated Functions Systems",
   arXiv:2309.05917, https://arxiv.org/abs/2309.05917. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05917.AffineCrypto

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# General Affine IFS Cryptosystem Framework (Section 2.3)

Formalization of Section 2.3 (`main.tex:203-222`) of Peyriere, Liu, Zheng, and Gong,
*Public key cryptosystems based on Iterated Functions Systems* (`arXiv:2309.05917`).

## Main definitions

* `Papers.arxiv_2309_05917.generalAffineLocalPoly`,
  `Papers.arxiv_2309_05917.generalAffinePublicPoly`,
  `Papers.arxiv_2309_05917.generalAffineEncrypt`, and
  `Papers.arxiv_2309_05917.generalAffineRecoverPoint`: key generation, encryption, and
  rational-point recovery for the general affine framework.
* `Papers.arxiv_2309_05917.generalAffineVarLenDecode`: base-$\nu$ length-suffix decoder.

## Main results

* Formalization-note counterexamples for `main.tex:206`
  (`generalAffine_nonInt_alpha_counterexample`), `main.tex:208`
  (`generalAffine_swapped_v_counterexample`), and `main.tex:215`
  (`generalAffine_exponent_counterexample`).
* `Papers.arxiv_2309_05917.generalAffine_eval_form`,
  `Papers.arxiv_2309_05917.generalAffinePublicPoly_ifsEval`,
  `Papers.arxiv_2309_05917.generalAffine_recoverPoint_eq`,
  `Papers.arxiv_2309_05917.generalAffine_fixedLen_decrypt_correct`, and
  `Papers.arxiv_2309_05917.generalAffine_varLen_decrypt_correct`: full repaired Section 2.3
  correctness theorems.
* `Papers.arxiv_2309_05917.section23_nonvacuity_witness`: concrete joint non-vacuity witness.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2309_05917

section Section23GeneralFramework

/-- Formalization Note (`main.tex:206`): without $\alpha \in \mathbb{Z}$, the claim
$\Phi_{f, w}(\alpha) = \alpha + k / \varpi^n$ for $k \in \mathbb{Z}$ fails even when $f$ satisfies
Definition 1 on $[\alpha, \alpha + \beta) \subset [0, +\infty)$: for $\alpha = 1/5, \beta = 1$,
$f_0(x) = x/2 + 1/2$, $f_1(x) = x/4 + 1/4$, the denominator lcm is $\varpi = 4$ yet
$4(\Phi_{f, [0]}(1/5) - 1/5) = 8/5 \notin \mathbb{Z}$. -/
theorem generalAffine_nonInt_alpha_counterexample :
    let f : Fin 2 → ℚ → ℚ := fun j x ↦ if j = 0 then x / 2 + 1 / 2 else x / 4 + 1 / 4
    let S : Set ℚ := Set.Ico (1 / 5 : ℚ) (6 / 5)
    let S_sub : Fin 2 → Set ℚ :=
      fun j ↦ if j = 0 then Set.Ico (3 / 5 : ℚ) (11 / 10) else Set.Ico (3 / 10 : ℚ) (11 / 20)
    HasSeparation f S S_sub ∧
    (¬ ∃ k : ℤ, ifsEval f [0] (1 / 5) = (1 / 5 : ℚ) + (k : ℚ) / 4) := by
  intro f S S_sub
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨⟨1 / 5, le_refl _, by norm_num⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro j x hx
    fin_cases j
    · simp only [S_sub, S, Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hx ⊢
      constructor <;> linarith
    · simp only [S_sub, S, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx ⊢
      constructor <;> linarith
  · intro j
    fin_cases j
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [f, S, S_sub, Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hx ⊢
        constructor <;> linarith
      · simp only [f, Fin.zero_eta, ↓reduceIte] at hxy
        linarith
      · simp only [S_sub, Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hy
        exact ⟨2 * y - 1, ⟨by linarith, by linarith⟩,
          by simp only [f, Fin.zero_eta, ↓reduceIte]; ring⟩
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [f, S, S_sub, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx ⊢
        constructor <;> linarith
      · simp only [f, Fin.mk_one, h10, ↓reduceIte] at hxy
        linarith
      · simp only [S_sub, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hy
        exact ⟨4 * y - 1, ⟨by linarith, by linarith⟩,
          by simp only [f, Fin.mk_one, h10, ↓reduceIte]; ring⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hx0 hx1
      simp only [S_sub, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx0 hx1
      linarith
    · rw [Set.disjoint_left]
      intro x hx1 hx0
      simp only [S_sub, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx0 hx1
      linarith
    · exact absurd rfl hij
  · rintro ⟨k, hk⟩
    have hval : ifsEval f [0] (1 / 5) = 3 / 5 := by
      simp only [ifsEval_singleton, f, ↓reduceIte]
      norm_num
    rw [hval] at hk
    have hk_eq : (k : ℚ) = 8 / 5 := by linarith
    have h5k : (5 * k : ℤ) = 8 := by exact_mod_cast (by linarith : (5 : ℚ) * (k : ℚ) = 8)
    omega

/-- Formalization Note (`main.tex:208`): the literal formula $v(x) = (x - a) / b$ swaps $a$ and
$b$ and is not the inverse of $u(x) = a x + b$; witnessed at $a = 2, b = 3, x = 0$. -/
theorem generalAffine_swapped_v_counterexample :
    let u : ℚ → ℚ := fun x ↦ 2 * x + 3
    let vLiteral : ℚ → ℚ := fun x ↦ (x - 2) / 3
    vLiteral (u 0) ≠ 0 := by
  norm_num

/-- Formalization Note (`main.tex:215`): when an encoded word $w'$ has length $|w'| > n$,
multiplying $\Phi_{f, w'}(\alpha) - \alpha$ by $\varpi^n$ (rather than $\varpi^N$ where
$N = n + L$ is the maximum encoded length) need not yield an integer; witnessed for
`exampleAffineIFS 0 1` ($\varpi = 3$), $n = 1$, and $w' = [1, 1]$. -/
theorem generalAffine_exponent_counterexample :
    ¬ ∃ k : ℤ, (3 : ℚ) ^ 1 * (ifsEval (exampleAffineIFS 0 1) [1, 1] 0 - 0) = (k : ℚ) := by
  rintro ⟨k, hk⟩
  have hval : ifsEval (exampleAffineIFS 0 1) [1, 1] 0 = 8 / 9 := by
    simp only [ifsEval_cons, ifsEval_nil, id_eq, exampleAffineIFS_one]
    norm_num
  rw [hval] at hk
  have h3k : (3 * k : ℤ) = 8 := by exact_mod_cast (by linarith : (3 : ℚ) * (k : ℚ) = 8)
  omega

/-- Denominator theorem for the repaired Section 2.3 framework (`main.tex:206`, with integer
$\alpha$ and integer base point $x_0 \in [\alpha, \alpha + \beta)$): if each affine map
$f_j(x) = c_j x + d_j$ has coefficients with denominator dividing $\varpi \ge 1$ and preserves
$[\alpha, \alpha + \beta)$, then $\Phi_{f, w}(x_0) = \alpha + k / \varpi^{|w|}$ for an integer
$0 \le k < \varpi^{|w|} \beta$. -/
theorem generalAffine_eval_form {ν ϖ : ℕ} (hϖ : 1 ≤ ϖ) {c d : Fin ν → ℚ}
    (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ))
    {α x₀ : ℤ} {β : ℚ} {S_sub : Fin ν → Set ℚ}
    (hsep : HasSeparation (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub)
    (hx₀ : (x₀ : ℚ) ∈ Set.Ico (α : ℚ) (α + β)) (w : List (Fin ν)) :
    ∃ k : ℤ, 0 ≤ k ∧ (k : ℚ) < (ϖ : ℚ) ^ w.length * β ∧
      ifsEval (fun j x ↦ c j * x + d j) w x₀ = (α : ℚ) + (k : ℚ) / (ϖ : ℚ) ^ w.length := by
  have hmem : ifsEval (fun j x ↦ c j * x + d j) w x₀ ∈ Set.Ico (α : ℚ) (α + β) :=
    hsep.ifsEval_mem w hx₀
  have hvarpi0 : (ϖ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvarpi_pos : (0 : ℚ) < (ϖ : ℚ) := Nat.cast_pos.mpr (by omega)
  suffices hexists : ∃ k : ℤ,
      ifsEval (fun j x ↦ c j * x + d j) w x₀ = (α : ℚ) + (k : ℚ) / (ϖ : ℚ) ^ w.length by
    obtain ⟨k, hk⟩ := hexists
    refine ⟨k, ?_, ?_, hk⟩
    · have hge : (α : ℚ) ≤ (α : ℚ) + (k : ℚ) / (ϖ : ℚ) ^ w.length := hk ▸ hmem.1
      have hdiv : 0 ≤ (k : ℚ) / (ϖ : ℚ) ^ w.length := by linarith
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := by
        have := mul_nonneg hdiv (pow_nonneg (le_of_lt hvarpi_pos) w.length)
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ hvarpi0)] at this
      exact_mod_cast hk0
    · have hlt : (α : ℚ) + (k : ℚ) / (ϖ : ℚ) ^ w.length < (α : ℚ) + β := hk ▸ hmem.2
      have hdiv : (k : ℚ) / (ϖ : ℚ) ^ w.length < β := by linarith
      exact (div_lt_iff₀ (pow_pos hvarpi_pos w.length)).mp hdiv |> fun h ↦ by linarith
  clear hmem
  induction w with
  | nil =>
    exact ⟨x₀ - α, by simp⟩
  | cons j u ih =>
    obtain ⟨k', hk'⟩ := ih
    obtain ⟨nc, hcj⟩ := hc j
    obtain ⟨nd, hdj⟩ := hd j
    refine ⟨nc * k' + ((nc - (ϖ : ℤ)) * α + nd) * (ϖ : ℤ) ^ u.length, ?_⟩
    simp only [ifsEval_cons, hk', hcj, hdj, List.length_cons, pow_succ]
    have hpow0 : (ϖ : ℚ) ^ u.length ≠ 0 := pow_ne_zero _ hvarpi0
    push_cast
    field_simp
    ring

/-- The general affine maps $f_j(x) = c_j x + d_j$ lifted to $\mathcal{R}_p[x]$ when their
coefficients have denominator dividing $\varpi$ with $\gcd(\varpi, p) = 1$. -/
noncomputable def generalAffineLocalPoly {ν ϖ : ℕ} (p : ℕ) (hϖ : 1 ≤ ϖ) (hcp : Nat.Coprime ϖ p)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ)) (j : Fin ν) : (localSubring p)[X] :=
  affinePoly
    ⟨c j, by obtain ⟨nc, h⟩ := hc j; rw [h]; exact div_mem_localSubring hϖ hcp⟩
    ⟨d j, by obtain ⟨nd, h⟩ := hd j; rw [h]; exact div_mem_localSubring hϖ hcp⟩

/-- Public-key polynomials $g_j = \psi(u^{-1} \circ f_j \circ u) \in \mathbb{F}_p[x]$ for the
repaired Section 2.3 framework (`main.tex:208`, using $u^{-1}(x) = (x - b) / a$). -/
noncomputable def generalAffinePublicPoly {ν ϖ : ℕ} (p : ℕ) [Fact p.Prime] (hϖ : 1 ≤ ϖ)
    (hcp : Nat.Coprime ϖ p) {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ)) (j : Fin ν) : (ZMod p)[X] :=
  psiPoly p ((uInvLocalPoly p ha hca b).comp
    ((generalAffineLocalPoly p hϖ hcp hc hd j).comp (uLocalPoly p a b)))

/-- Encryption in the general affine framework (`main.tex:212`): $c = \Phi_{g, w}(\gamma)$ where
$\gamma = \psi(u^{-1}(x_0))$. -/
noncomputable def generalAffineEncrypt {ν ϖ : ℕ} (p : ℕ) [Fact p.Prime] (hϖ : 1 ≤ ϖ)
    (hcp : Nat.Coprime ϖ p) {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ)) (x₀ : ℤ) (w : List (Fin ν)) : ZMod p :=
  (polyIfsEval (generalAffinePublicPoly p hϖ hcp ha hca b hc hd) w).eval
    (exampleGamma p ha hca b x₀)

/-- Repaired rational-point recovery formula (`main.tex:215`, with exponent $N$ bounding the
encoded word length): $\alpha + \mathrm{rem}_p(\varpi^N (u(c) - \varphi(\alpha))) / \varpi^N$. -/
def generalAffineRecoverPoint (p ϖ N a b : ℕ) (α : ℤ) (ct : ZMod p) : ℚ :=
  (α : ℚ) + (remP p ((ϖ : ZMod p) ^ N * (((a : ZMod p) * ct + (b : ZMod p)) - (α : ZMod p))) : ℚ) /
    (ϖ : ℚ) ^ N

private theorem generalAffineLocalPoly_ifsEval_coe {ν ϖ : ℕ} (p : ℕ) (hϖ : 1 ≤ ϖ)
    (hcp : Nat.Coprime ϖ p) {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ)) (w : List (Fin ν)) (x : localSubring p) :
    (((polyIfsEval (generalAffineLocalPoly p hϖ hcp hc hd) w).eval x : localSubring p) : ℚ) =
      ifsEval (fun j t ↦ c j * t + d j) w (x : ℚ) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [polyIfsEval_cons, Polynomial.eval_comp, ifsEval_cons, generalAffineLocalPoly,
      affinePoly_eval]
    change c a * (((polyIfsEval (generalAffineLocalPoly p hϖ hcp hc hd) u).eval x :
      localSubring p) : ℚ) + d a = c a * ifsEval (fun j t ↦ c j * t + d j) u (x : ℚ) + d a
    rw [ih]

/-- Conjugation law for the general affine framework (`main.tex:208`). -/
theorem generalAffinePublicPoly_ifsEval {ν ϖ : ℕ} (p : ℕ) [Fact p.Prime] (hϖ : 1 ≤ ϖ)
    (hcp : Nat.Coprime ϖ p) {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ)) (w : List (Fin ν)) :
    polyIfsEval (generalAffinePublicPoly p hϖ hcp ha hca b hc hd) w =
      psiPoly p ((uInvLocalPoly p ha hca b).comp
        ((polyIfsEval (generalAffineLocalPoly p hϖ hcp hc hd) w).comp (uLocalPoly p a b))) := by
  have hconj := polyIfsEval_conj (generalAffineLocalPoly p hϖ hcp hc hd)
    (uLocalPoly_comp_uInvLocalPoly p ha hca b) (uInvLocalPoly_comp_uLocalPoly p ha hca b) w
  calc
    polyIfsEval (generalAffinePublicPoly p hϖ hcp ha hca b hc hd) w
        = psiPoly p (polyIfsEval (fun j ↦ (uInvLocalPoly p ha hca b).comp
            ((generalAffineLocalPoly p hϖ hcp hc hd j).comp (uLocalPoly p a b))) w) :=
          (psiPoly_polyIfsEval _ w).symm
    _ = psiPoly p ((uInvLocalPoly p ha hca b).comp
          ((polyIfsEval (generalAffineLocalPoly p hϖ hcp hc hd) w).comp (uLocalPoly p a b))) := by
          rw [hconj]

/-- Exact rational recovery for the repaired Section 2.3 framework: whenever $|w| \le N$ and
$\beta \varpi^N \le p$ (in particular $p > \beta \varpi^N$), `generalAffineRecoverPoint` recovers
$\Phi_{f, w}(x_0)$ identically. -/
theorem generalAffine_recoverPoint_eq {ν ϖ p N a b : ℕ} [Fact p.Prime] (hϖ : 1 ≤ ϖ)
    (hcp : Nat.Coprime ϖ p) (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ))
    {α x₀ : ℤ} {β : ℚ} {S_sub : Fin ν → Set ℚ}
    (hsep : HasSeparation (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub)
    (hx₀ : (x₀ : ℚ) ∈ Set.Ico (α : ℚ) (α + β))
    (hp_ge : β * (ϖ : ℚ) ^ N ≤ (p : ℚ))
    {w : List (Fin ν)} (hw : w.length ≤ N) :
    generalAffineRecoverPoint p ϖ N a b α
      (generalAffineEncrypt p hϖ hcp ha hca b hc hd x₀ w) =
      ifsEval (fun j x ↦ c j * x + d j) w x₀ := by
  obtain ⟨m, hm0, hmlt, heq⟩ := generalAffine_eval_form hϖ hc hd hsep hx₀ w
  let k : ℤ := m * (ϖ : ℤ) ^ (N - w.length)
  have hk0 : 0 ≤ k := by positivity
  have hvarpi_pos : (0 : ℚ) < (ϖ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hvarpi0 : (ϖ : ℚ) ≠ 0 := ne_of_gt hvarpi_pos
  have hklt_q : (k : ℚ) < (p : ℚ) := by
    have hpow : (ϖ : ℚ) ^ w.length * (ϖ : ℚ) ^ (N - w.length) = (ϖ : ℚ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hw]
    have h1 : (k : ℚ) < (ϖ : ℚ) ^ N * β := by
      simp only [k, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      calc
        (m : ℚ) * (ϖ : ℚ) ^ (N - w.length)
            < ((ϖ : ℚ) ^ w.length * β) * (ϖ : ℚ) ^ (N - w.length) :=
              mul_lt_mul_of_pos_right hmlt (pow_pos hvarpi_pos _)
        _ = (ϖ : ℚ) ^ N * β := by rw [← hpow]; ring
    linarith
  have hklt : k < (p : ℤ) := by exact_mod_cast hklt_q
  have hrat_diff : ifsEval (fun j x ↦ c j * x + d j) w x₀ - (α : ℚ) = (k : ℚ) / (ϖ : ℚ) ^ N := by
    rw [heq, add_sub_cancel_left]
    have hpow : (ϖ : ℚ) ^ w.length * (ϖ : ℚ) ^ (N - w.length) = (ϖ : ℚ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hw]
    have h1 : (ϖ : ℚ) ^ (N - w.length) ≠ 0 := pow_ne_zero _ hvarpi0
    have h2 : (ϖ : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ hvarpi0
    simp only [k, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [← hpow]
    field_simp
  let x₀L : localSubring p := ⟨(x₀ : ℚ), intCast_mem_localSubring p x₀⟩
  let αL : localSubring p := ⟨(α : ℚ), intCast_mem_localSubring p α⟩
  let yL : localSubring p :=
    (polyIfsEval (generalAffineLocalPoly p hϖ hcp hc hd) w).eval x₀L
  let ϖPowL : localSubring p :=
    ⟨(((ϖ : ℤ) ^ N : ℤ) : ℚ), intCast_mem_localSubring p ((ϖ : ℤ) ^ N)⟩
  have hu_ct : (a : ZMod p) * generalAffineEncrypt p hϖ hcp ha hca b hc hd x₀ w + (b : ZMod p) =
      psi p yL :=
    u_eval_conj_exampleGamma p ha hca b (generalAffineLocalPoly p hϖ hcp hc hd) x₀ w
  have hyL_coe : (yL : ℚ) = ifsEval (fun j x ↦ c j * x + d j) w x₀ :=
    generalAffineLocalPoly_ifsEval_coe p hϖ hcp hc hd w x₀L
  have hprod_eq : ϖPowL * (yL - αL) = ⟨(k : ℚ), intCast_mem_localSubring p k⟩ := by
    apply Subtype.ext
    change (((ϖ : ℤ) ^ N : ℤ) : ℚ) * ((yL : ℚ) - (α : ℚ)) = (k : ℚ)
    rw [hyL_coe, hrat_diff]
    have hN : (ϖ : ℚ) ^ N ≠ 0 := pow_ne_zero _ hvarpi0
    push_cast
    field_simp
  have hpsi_ϖ : psi p ϖPowL = (ϖ : ZMod p) ^ N := by
    simpa [ϖPowL] using psi_intCast (p := p) ((ϖ : ℤ) ^ N)
  have hpsi_α : psi p αL = (α : ZMod p) := psi_intCast (p := p) α
  have hpsi_k : psi p ⟨(k : ℚ), intCast_mem_localSubring p k⟩ = (k : ZMod p) :=
    psi_intCast (p := p) k
  have hmod : (ϖ : ZMod p) ^ N *
      (((a : ZMod p) * generalAffineEncrypt p hϖ hcp ha hca b hc hd x₀ w + (b : ZMod p)) -
        (α : ZMod p)) = (k : ZMod p) := by
    rw [hu_ct, ← hpsi_ϖ, ← hpsi_α, ← map_sub, ← map_mul, hprod_eq, hpsi_k]
  have hrem : remP p ((ϖ : ZMod p) ^ N *
      (((a : ZMod p) * generalAffineEncrypt p hϖ hcp ha hca b hc hd x₀ w + (b : ZMod p)) -
        (α : ZMod p))) = k := by
    rw [hmod]
    exact remP_intCast hk0 hklt
  rw [generalAffineRecoverPoint, hrem, ← hrat_diff]
  ring

/-- Fixed-length decryption correctness for the repaired Section 2.3 general affine framework. -/
theorem generalAffine_fixedLen_decrypt_correct {ν ϖ p n a b : ℕ} [Fact p.Prime] (hϖ : 1 ≤ ϖ)
    (hcp : Nat.Coprime ϖ p) (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ))
    {α x₀ : ℤ} {β : ℚ} {S_sub : Fin ν → Set ℚ}
    (hsep : HasSeparation (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub)
    (hx₀ : (x₀ : ℚ) ∈ Set.Ico (α : ℚ) (α + β))
    (hp_ge : β * (ϖ : ℚ) ^ n ≤ (p : ℚ))
    {w : List (Fin ν)} (hw : w.length = n) :
    algo1 (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub n
      (generalAffineRecoverPoint p ϖ n a b α
        (generalAffineEncrypt p hϖ hcp ha hca b hc hd x₀ w)) = some w := by
  rw [generalAffine_recoverPoint_eq hϖ hcp ha hca hc hd hsep hx₀ hp_ge (le_of_eq hw), ← hw]
  exact algo1_ifsEval hsep w hx₀

/-- Variable-length decoder stripping and checking the rightmost `L = Nat.clog ν (n + 1)`
base-$\nu$ length digits (`main.tex:212-217`, repaired bit width). -/
def generalAffineVarLenDecode (ν n : ℕ) (u : List (Fin ν)) : Option (List (Fin ν)) :=
  let L := Nat.clog ν (n + 1)
  if L ≤ u.length then
    let body := u.take (u.length - L)
    let lenDigits := u.drop (u.length - L)
    if decodeBaseDigits ν lenDigits = body.length then some body else none
  else none

/-- Full variable-length decryption correctness for the repaired Section 2.3 framework
(`main.tex:205-217`): for $\nu \ge 2$, $L = \lceil \log_\nu (n + 1) \rceil$, $N = n + L$, prime
$p \ge \beta \varpi^N$ coprime to $\varpi$ and $a$, and any non-periodic integer base point
$x_0 \in [\alpha, \alpha + \beta)$ (for example $x_0 \notin \bigcup_j S_j$), encrypting
$w' = w \cdot \mathrm{base}_\nu(|w|)$ and decrypting via `generalAffineRecoverPoint`, Algorithm 2,
and length-suffix stripping recovers `w` identically. -/
theorem generalAffine_varLen_decrypt_correct {ν ϖ p n a b : ℕ} [Fact p.Prime] (hν : 2 ≤ ν)
    (hϖ : 1 ≤ ϖ) (hcp : Nat.Coprime ϖ p) (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    {c d : Fin ν → ℚ} (hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (ϖ : ℚ))
    (hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (ϖ : ℚ))
    {α x₀ : ℤ} {β : ℚ} {S_sub : Fin ν → Set ℚ}
    (hsep : HasSeparation (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub)
    (hx₀ : (x₀ : ℚ) ∈ Set.Ico (α : ℚ) (α + β))
    (hnp : IsNonPeriodicAt (fun j x ↦ c j * x + d j) (x₀ : ℚ))
    (hp_ge : β * (ϖ : ℚ) ^ (n + Nat.clog ν (n + 1)) ≤ (p : ℚ))
    {w : List (Fin ν)} (hw : w.length ≤ n) :
    let L := Nat.clog ν (n + 1)
    let N := n + L
    let w' := w ++ encodeBaseDigits ν (by omega) L w.length
    let ct := generalAffineEncrypt p hϖ hcp ha hca b hc hd x₀ w'
    let y := generalAffineRecoverPoint p ϖ N a b α ct
    (algo2Fuel (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub N x₀ y).bind
      (generalAffineVarLenDecode ν n) = some w := by
  intro L N w' ct y
  have hw'_len : w'.length = w.length + L := by
    simp [w', encodeBaseDigits_length]
  have hw'_le : w'.length ≤ N := by omega
  have hy : y = ifsEval (fun j x ↦ c j * x + d j) w' x₀ :=
    generalAffine_recoverPoint_eq hϖ hcp ha hca hc hd hsep hx₀ hp_ge hw'_le
  have halgo : algo2Fuel (fun j x ↦ c j * x + d j) (Set.Ico (α : ℚ) (α + β)) S_sub N x₀ y =
      some w' := by
    rw [hy]
    exact algo2Fuel_ifsEval hsep hx₀ hnp w' hw'_le
  rw [halgo, Option.bind_some]
  have hm_lt : w.length < ν ^ L := by
    have hpow : n + 1 ≤ ν ^ L := Nat.le_pow_clog (by omega) (n + 1)
    omega
  have hdec : decodeBaseDigits ν (encodeBaseDigits ν (by omega) L w.length) = w.length :=
    decodeBaseDigits_encodeBaseDigits (by omega) hm_lt
  have hlen_ge : L ≤ w'.length := by omega
  have hsub_len : w'.length - L = w.length := by omega
  have htake : w'.take (w'.length - L) = w := by
    rw [hsub_len]
    simp [w']
  have hdrop : w'.drop (w'.length - L) = encodeBaseDigits ν (by omega) L w.length := by
    rw [hsub_len]
    simp [w']
  simp only [generalAffineVarLenDecode, L, hlen_ge, ↓reduceIte, htake, hdrop, hdec]

/-- Joint non-vacuity witness for Section 2.3: on $S = [0, 3)$ with $f_0(x) = x / 3$,
$f_1(x) = (x + 6) / 3$, integer base point $x_0 = 1 \in [0, 3) \setminus ([0, 1) \cup [2, 3))$,
$\varpi = 3$, $n = 2$, $L = 2$, $N = 4$, prime $p = 251 > 3 \cdot 3^4 = 243$, $a = 7, b = 11$,
every hypothesis of `generalAffine_varLen_decrypt_correct` is jointly inhabited and recovers
`[0, 1]`. -/
theorem section23_nonvacuity_witness :
    let c : Fin 2 → ℚ := fun _ ↦ 1 / 3
    let d : Fin 2 → ℚ := fun j ↦ if j = 0 then 0 else 2
    let S_sub : Fin 2 → Set ℚ := fun j ↦ if j = 0 then Set.Ico 0 1 else Set.Ico 2 3
    let hc : ∀ j, ∃ nc : ℤ, c j = (nc : ℚ) / (3 : ℚ) := fun _ ↦ ⟨1, by norm_num [c]⟩
    let hd : ∀ j, ∃ nd : ℤ, d j = (nd : ℚ) / (3 : ℚ) := fun j ↦ by
      fin_cases j
      · exact ⟨0, by norm_num [d]⟩
      · exact ⟨6, by norm_num [d]⟩
    let w : List (Fin 2) := [0, 1]
    let w' := w ++ encodeBaseDigits 2 (by omega) (Nat.clog 2 3) w.length
    let ct := @generalAffineEncrypt 2 3 251 ⟨by norm_num⟩ (by omega) (by decide) 7 (by omega)
      (by decide) 11 c d hc hd 1 w'
    let y := generalAffineRecoverPoint 251 3 (2 + Nat.clog 2 3) 7 11 0 ct
    (algo2Fuel (fun j x ↦ c j * x + d j) (Set.Ico (0 : ℚ) 3) S_sub (2 + Nat.clog 2 3) 1 y).bind
      (generalAffineVarLenDecode 2 2) = some w := by
  have : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let c : Fin 2 → ℚ := fun _ ↦ 1 / 3
  let d : Fin 2 → ℚ := fun j ↦ if j = 0 then 0 else 2
  let S_sub : Fin 2 → Set ℚ := fun j ↦ if j = 0 then Set.Ico 0 1 else Set.Ico 2 3
  have hsep : HasSeparation (fun j x ↦ c j * x + d j) (Set.Ico (0 : ℚ) (0 + 3)) S_sub := by
    refine ⟨⟨0, le_refl 0, by norm_num⟩, ?_, ?_, ?_⟩
    · intro j x hx
      fin_cases j
      · simp only [S_sub, Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hx ⊢
        constructor <;> linarith
      · simp only [S_sub, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx ⊢
        constructor <;> linarith
    · intro j
      fin_cases j
      · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
        · simp only [c, d, S_sub, Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hx ⊢
          constructor <;> linarith
        · simp only [c, d, Fin.zero_eta, ↓reduceIte] at hxy
          linarith
        · simp only [S_sub, Fin.zero_eta, ↓reduceIte, Set.mem_Ico] at hy
          exact ⟨3 * y, ⟨by linarith, by linarith⟩,
            by simp only [c, d, Fin.zero_eta, ↓reduceIte]; ring⟩
      · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
        · simp only [c, d, S_sub, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx ⊢
          constructor <;> linarith
        · simp only [c, d, Fin.mk_one, h10, ↓reduceIte] at hxy
          linarith
        · simp only [S_sub, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hy
          exact ⟨3 * (y - 2), ⟨by linarith, by linarith⟩,
            by simp only [c, d, Fin.mk_one, h10, ↓reduceIte]; ring⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [Set.disjoint_left]
        intro x hx0 hx1
        simp only [S_sub, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx0 hx1
        linarith
      · rw [Set.disjoint_left]
        intro x hx1 hx0
        simp only [S_sub, Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte, Set.mem_Ico] at hx0 hx1
        linarith
      · exact absurd rfl hij
  have hx₀ : ((1 : ℤ) : ℚ) ∈ Set.Ico ((0 : ℤ) : ℚ) ((0 : ℤ) + 3) := by
    norm_num [Set.mem_Ico]
  have hnp : IsNonPeriodicAt (fun j x ↦ c j * x + d j) ((1 : ℤ) : ℚ) := by
    refine isNonPeriodicAt_of_not_mem_sub hsep hx₀ ?_
    intro j
    fin_cases j <;> simp [S_sub, Fin.zero_eta, Fin.mk_one, h10, Set.mem_Ico]
  have hclog : Nat.clog 2 3 = 2 := by decide
  have hp_ge : (3 : ℚ) * (3 : ℚ) ^ (2 + Nat.clog 2 3) ≤ (251 : ℚ) := by
    rw [hclog]
    norm_num
  have hmain := generalAffine_varLen_decrypt_correct (ν := 2) (ϖ := 3) (p := 251) (n := 2) (a := 7)
    (b := 11) (le_refl 2) (by omega) (by decide) (by omega) (by decide)
    (c := c) (d := d) (fun _ ↦ ⟨1, by norm_num [c]⟩)
    (fun j ↦ by fin_cases j <;> [exact ⟨0, by norm_num [d]⟩; exact ⟨6, by norm_num [d]⟩])
    (α := 0) (x₀ := 1) (β := 3) hsep hx₀ hnp hp_ge (w := [0, 1]) (by simp)
  simpa [c, d, S_sub] using hmain

end Section23GeneralFramework

end Papers.arxiv_2309_05917
