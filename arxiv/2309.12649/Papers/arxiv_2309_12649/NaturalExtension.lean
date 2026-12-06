module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Natural Extension Dynamics and Extended Invariant Measure $\overline{\rho}_N$

Two-sided natural extension dynamics on $I \times I$ and the extended invariant probability
measure $\overline{\rho}_N$ for Rényi-type continued fractions:

1. **Natural extension and signed iterates** (`renyiNatExt`, `renyiNatExtInv`,
   `renyiNatExtEquivIco`, `renyiNatExtZPow`): forward map $\overline{R}_N(x, y) =
   (R_N(x), u_{N, a_1(x)}(y))$, inverse $(\overline{R}_N)^{-1}(x, y) =
   (u_{N, a_1(y)}(x), R_N(y))$, bijection on $[0, 1)^2$, finite continued fraction iteration
   formulas, and $\mathbb{Z}$-indexed powers satisfying the group law on $[0, 1)^2$.
2. **Extended invariant measure** (`renyiExtDensity`, `renyiExtMeasure`): density
   $(\log(N / (N - 1)))^{-1} N / (N - (1 - x)(1 - y))^2$, null boundary $\{x = 1 \vee y = 1\}$,
   Doeblin disintegration along both coordinates, $\rho_N$ marginals, probability measure
   structure, explicit two-dimensional cumulative distribution, and exact invariance under
   $\overline{R}_N$, $(\overline{R}_N)^{-1}$, and $(\overline{R}_N)^l$.

## Main declarations

- `Papers.arxiv_2309_12649.renyiNatExt`, `Papers.arxiv_2309_12649.renyiNatExtInv`,
  `Papers.arxiv_2309_12649.renyiNatExtEquivIco`, `Papers.arxiv_2309_12649.renyiNatExtZPow`
- `Papers.arxiv_2309_12649.renyiExtDensity`, `Papers.arxiv_2309_12649.renyiExtMeasure`,
  `Papers.arxiv_2309_12649.isProbabilityMeasure_renyiExtMeasure`,
  `Papers.arxiv_2309_12649.renyiExtMeasure_real_prod_eq_integral_fst`,
  `Papers.arxiv_2309_12649.renyiExtMeasure_real_prod_eq_integral_snd`,
  `Papers.arxiv_2309_12649.measurePreserving_renyiNatExt`,
  `Papers.arxiv_2309_12649.measurePreserving_renyiNatExtInv`,
  `Papers.arxiv_2309_12649.measurePreserving_renyiNatExtZPow`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 2.2, eqs. `(2.2)`–`(2.5)` (lines 186–211): `renyiNatExt`, `renyiNatExtInv`,
  `renyiNatExtInv_renyiNatExt`, `renyiNatExt_renyiNatExtInv`, `renyiNatExtEquivIco`,
  `iterate_renyiNatExt_of_ne_one`, `iterate_renyiNatExt_eq_renyiFiniteEval`,
  `iterate_renyiNatExtInv_of_ne_one`, `iterate_renyiNatExtInv_eq_renyiFiniteEval`,
  `renyiNatExtZPow`, `renyiNatExtZPow_add`.
- Section 2.2, eq. `(2.6)` (lines 213–226) and Section 4 (line 1136): `renyiExtDensity`,
  `renyiExtMeasure`, `renyiExtMeasure_real_prod_eq_integral_fst`,
  `renyiExtMeasure_real_prod_eq_integral_snd`, `renyiExtMeasure_prod_univ`,
  `renyiExtMeasure_univ_prod`, `isProbabilityMeasure_renyiExtMeasure`,
  `measurePreserving_renyiNatExt`, `measurePreserving_renyiNatExtInv`,
  `measurePreserving_renyiNatExtZPow`.

## Formalization Notes

In `arXiv:2309.12649v1`, Section 2.2 (eqs. `(2.2)`–`(2.5)` and line 194), bijectivity of
$\overline{R}_N$ on $I^2$ and the iterate formulas are written for all $(x, y) \in I^2$. Because
$(R_N \circ u_{N, i})(1) = 0 \neq 1$ and $a_1(u_{N, i}(1)) = i + 1$ (see `Basic.lean`),
$\overline{R}_N(1, y) = (0, 1)$ collapses $\{1\} \times I$. Restricting to the
$\overline{\rho}_N$-conull square $[0, 1)^2 = \{p \in I \times I \mid p_1 \neq 1 \wedge
p_2 \neq 1\}$ restores exact bijectivity (`renyiNatExtEquivIco`), all iteration identities, and
$\overline{\rho}_N$-almost everywhere validity on $I^2$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1
private lemma le_one_I (x : I) : x ≤ (1 : I) := Subtype.coe_le_coe.1 x.2.2
private lemma Iic_eq_Icc_zero (s : I) : Set.Iic s = Set.Icc 0 s := by
  ext x; exact ⟨fun h ↦ ⟨zero_le_I x, h⟩, fun h ↦ h.2⟩
private lemma Iic_one_eq_univ : Set.Iic (1 : I) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_one_I x⟩

/-! ### 1. Natural Extension, Inverse, Bijection on $[0, 1)^2$, and Signed Iterates -/

/-- Natural extension $\overline{R}_N : I \times I \to I \times I$ of `renyiMap N`, given by
$(x, y) \mapsto (R_N(x), u_{N, a_1(x)}(y))$. -/
@[nolint defsWithUnderscore]
def renyiNatExt (N : ℕ) (p : I × I) : I × I :=
  (renyiMap N p.1, renyiExtBranch N (renyiDigit₁ N p.1) p.2)
theorem renyiNatExt_def (N : ℕ) (p : I × I) :
    renyiNatExt N p = (renyiMap N p.1, renyiExtBranch N (renyiDigit₁ N p.1) p.2) := by rfl
@[simp, grind =] theorem fst_renyiNatExt (N : ℕ) (p : I × I) :
    (renyiNatExt N p).1 = renyiMap N p.1 := by rfl
@[simp, grind =] theorem snd_renyiNatExt (N : ℕ) (p : I × I) :
    (renyiNatExt N p).2 = renyiExtBranch N (renyiDigit₁ N p.1) p.2 := by rfl
/-- When $p_1 \neq 1$, the second coordinate of `renyiNatExt N p` applies `renyiBranch` at
`renyiNatDigit N 1 p.1`. -/
theorem snd_renyiNatExt_of_ne_one (N : ℕ) {p : I × I} (hp₁ : p.1 ≠ 1) :
    (renyiNatExt N p).2 = renyiBranch N (renyiNatDigit N 1 p.1) p.2 := by
  rw [snd_renyiNatExt, ← renyiDigit_one_eq, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp₁),
    renyiExtBranch_coe]
/-- Inverse transformation $(\overline{R}_N)^{-1} : I \times I \to I \times I$, given by
$(x, y) \mapsto (u_{N, a_1(y)}(x), R_N(y))$. -/
@[nolint defsWithUnderscore]
def renyiNatExtInv (N : ℕ) (p : I × I) : I × I :=
  (renyiExtBranch N (renyiDigit₁ N p.2) p.1, renyiMap N p.2)
theorem renyiNatExtInv_def (N : ℕ) (p : I × I) :
    renyiNatExtInv N p = (renyiExtBranch N (renyiDigit₁ N p.2) p.1, renyiMap N p.2) := by rfl
@[simp, grind =] theorem fst_renyiNatExtInv (N : ℕ) (p : I × I) :
    (renyiNatExtInv N p).1 = renyiExtBranch N (renyiDigit₁ N p.2) p.1 := by rfl
@[simp, grind =] theorem snd_renyiNatExtInv (N : ℕ) (p : I × I) :
    (renyiNatExtInv N p).2 = renyiMap N p.2 := by rfl
/-- When $p_2 \neq 1$, the first coordinate of `renyiNatExtInv N p` applies `renyiBranch` at
`renyiNatDigit N 1 p.2`. -/
theorem fst_renyiNatExtInv_of_ne_one (N : ℕ) {p : I × I} (hp₂ : p.2 ≠ 1) :
    (renyiNatExtInv N p).1 = renyiBranch N (renyiNatDigit N 1 p.2) p.1 := by
  rw [fst_renyiNatExtInv, ← renyiDigit_one_eq, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp₂),
    renyiExtBranch_coe]
/-- Conjugacy identity $(\overline{R}_N)^{-1} = \mathrm{swap} \circ \overline{R}_N \circ
\mathrm{swap}$ on $I \times I$. -/
theorem renyiNatExtInv_eq_swap_comp (N : ℕ) :
    renyiNatExtInv N = Prod.swap ∘ renyiNatExt N ∘ Prod.swap := by
  ext ⟨x, y⟩ <;> simp [renyiNatExtInv_def, renyiNatExt_def]
/-- `renyiNatExt N` is Borel measurable on $I \times I$. -/
@[fun_prop] theorem measurable_renyiNatExt (N : ℕ) : Measurable (renyiNatExt N) := by
  have h : renyiNatExt N = fun p : I × I ↦
      (renyiMap N p.1, renyiExtBranch N (renyiDigit₁ N p.1) p.2) := funext (renyiNatExt_def N)
  rw [h]
  exact Measurable.prodMk ((measurable_renyiMap N).comp measurable_fst)
    ((measurable_renyiExtBranch N).comp
      (((measurable_renyiDigit₁ N).comp measurable_fst).prodMk measurable_snd))
/-- `renyiNatExtInv N` is Borel measurable on $I \times I$. -/
@[fun_prop] theorem measurable_renyiNatExtInv (N : ℕ) : Measurable (renyiNatExtInv N) := by
  have h : renyiNatExtInv N = fun p : I × I ↦
      (renyiExtBranch N (renyiDigit₁ N p.2) p.1, renyiMap N p.2) := funext (renyiNatExtInv_def N)
  rw [h]
  exact Measurable.prodMk
    ((measurable_renyiExtBranch N).comp
      (((measurable_renyiDigit₁ N).comp measurable_snd).prodMk measurable_fst))
    ((measurable_renyiMap N).comp measurable_snd)
/-- The first coordinate of `renyiNatExt N p` never equals $1$. -/
theorem fst_renyiNatExt_ne_one (N : ℕ) (p : I × I) : (renyiNatExt N p).1 ≠ 1 :=
  renyiMap_ne_one N p.1
/-- For $1 \le N$ and $p_1 \neq 1$, the second coordinate of `renyiNatExt N p` never equals $1$. -/
theorem snd_renyiNatExt_ne_one {N : ℕ} (hN : 1 ≤ N) {p : I × I} (hp₁ : p.1 ≠ 1) :
    (renyiNatExt N p).2 ≠ 1 := by
  rw [snd_renyiNatExt_of_ne_one N hp₁]
  exact renyiBranch_ne_one hN (le_renyiNatDigit hN (Or.inl hp₁)) p.2
/-- For $1 \le N$ and $p_2 \neq 1$, the first coordinate of `renyiNatExtInv N p` never equals
$1$. -/
theorem fst_renyiNatExtInv_ne_one {N : ℕ} (hN : 1 ≤ N) {p : I × I} (hp₂ : p.2 ≠ 1) :
    (renyiNatExtInv N p).1 ≠ 1 := by
  rw [fst_renyiNatExtInv_of_ne_one N hp₂]
  exact renyiBranch_ne_one hN (le_renyiNatDigit hN (Or.inl hp₂)) p.1
/-- The second coordinate of `renyiNatExtInv N p` never equals $1$. -/
theorem snd_renyiNatExtInv_ne_one (N : ℕ) (p : I × I) : (renyiNatExtInv N p).2 ≠ 1 :=
  renyiMap_ne_one N p.2
/-- Left-inverse identity $(\overline{R}_N)^{-1}(\overline{R}_N(p)) = p$ for $1 \le N$ and
$p_1 \neq 1$, $p_2 \neq 1$. -/
theorem renyiNatExtInv_renyiNatExt {N : ℕ} (hN : 1 ≤ N) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiNatExtInv N (renyiNatExt N p) = p := by
  have hi : N ≤ renyiNatDigit N 1 p.1 := le_renyiNatDigit hN (Or.inl hp₁)
  ext : 1
  · rw [fst_renyiNatExtInv, fst_renyiNatExt, snd_renyiNatExt_of_ne_one N hp₁,
      renyiDigit₁_renyiBranch hN hi hp₂, renyiExtBranch_coe,
      renyiBranch_renyiNatDigit_renyiMap hN hp₁]
  · rw [snd_renyiNatExtInv, snd_renyiNatExt_of_ne_one N hp₁, renyiMap_renyiBranch hN hi hp₂]
/-- Right-inverse identity $\overline{R}_N((\overline{R}_N)^{-1}(p)) = p$ for $1 \le N$ and
$p_1 \neq 1$, $p_2 \neq 1$. -/
theorem renyiNatExt_renyiNatExtInv {N : ℕ} (hN : 1 ≤ N) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiNatExt N (renyiNatExtInv N p) = p := by
  have h := renyiNatExtInv_renyiNatExt hN (p := Prod.swap p) hp₂ hp₁
  simpa [renyiNatExtInv_eq_swap_comp] using congr_arg Prod.swap h
/-- Bijection induced by `renyiNatExt N` and `renyiNatExtInv N` on $[0, 1) \times [0, 1)$ for
$1 \le N$. -/
@[nolint defsWithUnderscore]
def renyiNatExtEquivIco {N : ℕ} (hN : 1 ≤ N) :
    ({x : I // x ≠ 1} × {x : I // x ≠ 1}) ≃ ({x : I // x ≠ 1} × {x : I // x ≠ 1}) where
  toFun q := (⟨(renyiNatExt N (q.1.1, q.2.1)).1, fst_renyiNatExt_ne_one N _⟩,
    ⟨(renyiNatExt N (q.1.1, q.2.1)).2, snd_renyiNatExt_ne_one hN q.1.2⟩)
  invFun q := (⟨(renyiNatExtInv N (q.1.1, q.2.1)).1, fst_renyiNatExtInv_ne_one hN q.2.2⟩,
    ⟨(renyiNatExtInv N (q.1.1, q.2.1)).2, snd_renyiNatExtInv_ne_one N _⟩)
  left_inv q := by
    have h := renyiNatExtInv_renyiNatExt hN (p := (q.1.1, q.2.1)) q.1.2 q.2.2
    ext1
    · exact Subtype.ext (congr_arg Prod.fst h)
    · exact Subtype.ext (congr_arg Prod.snd h)
  right_inv q := by
    have h := renyiNatExt_renyiNatExtInv hN (p := (q.1.1, q.2.1)) q.1.2 q.2.2
    ext1
    · exact Subtype.ext (congr_arg Prod.fst h)
    · exact Subtype.ext (congr_arg Prod.snd h)
theorem renyiNatExtEquivIco_def {N : ℕ} (hN : 1 ≤ N)
    (q : {x : I // x ≠ 1} × {x : I // x ≠ 1}) :
    renyiNatExtEquivIco hN q =
      (⟨(renyiNatExt N (q.1.1, q.2.1)).1, fst_renyiNatExt_ne_one N _⟩,
       ⟨(renyiNatExt N (q.1.1, q.2.1)).2, snd_renyiNatExt_ne_one hN q.1.2⟩) := by rfl
@[simp, grind =] theorem coe_fst_renyiNatExtEquivIco {N : ℕ} (hN : 1 ≤ N)
    (q : {x : I // x ≠ 1} × {x : I // x ≠ 1}) :
    ((renyiNatExtEquivIco hN q).1 : I) = (renyiNatExt N (q.1.1, q.2.1)).1 := by rfl
@[simp, grind =] theorem coe_snd_renyiNatExtEquivIco {N : ℕ} (hN : 1 ≤ N)
    (q : {x : I // x ≠ 1} × {x : I // x ≠ 1}) :
    ((renyiNatExtEquivIco hN q).2 : I) = (renyiNatExt N (q.1.1, q.2.1)).2 := by rfl
@[simp, grind =] theorem coe_fst_renyiNatExtEquivIco_symm {N : ℕ} (hN : 1 ≤ N)
    (q : {x : I // x ≠ 1} × {x : I // x ≠ 1}) :
    (((renyiNatExtEquivIco hN).symm q).1 : I) = (renyiNatExtInv N (q.1.1, q.2.1)).1 := by rfl
@[simp, grind =] theorem coe_snd_renyiNatExtEquivIco_symm {N : ℕ} (hN : 1 ≤ N)
    (q : {x : I // x ≠ 1} × {x : I // x ≠ 1}) :
    (((renyiNatExtEquivIco hN).symm q).2 : I) = (renyiNatExtInv N (q.1.1, q.2.1)).2 := by rfl
@[simp, grind =] theorem fst_iterate_renyiNatExt (N n : ℕ) (p : I × I) :
    ((renyiNatExt N)^[n] p).1 = (renyiMap N)^[n] p.1 :=
  (Function.Semiconj.iterate_right (fun q : I × I ↦ fst_renyiNatExt N q) n) p
@[simp, grind =] theorem snd_iterate_renyiNatExtInv (N n : ℕ) (p : I × I) :
    ((renyiNatExtInv N)^[n] p).2 = (renyiMap N)^[n] p.2 :=
  (Function.Semiconj.iterate_right (fun q : I × I ↦ snd_renyiNatExtInv N q) n) p
/-- Forward iteration formula $(\overline{R}_N)^n(x, y) = (R_N^n(x), s^y_{N, n}(a_1(x), \ldots,
a_n(x)))$ for $p_1 \neq 1$. -/
theorem iterate_renyiNatExt_of_ne_one (N n : ℕ) {p : I × I} (hp₁ : p.1 ≠ 1) :
    (renyiNatExt N)^[n] p =
      ((renyiMap N)^[n] p.1,
       renyiWordState N p.2 (fun k : Fin n ↦ renyiNatDigit N (k.1 + 1) p.1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, renyiNatExt_def]
    simp only [Prod.mk.injEq, Function.iterate_succ_apply', true_and]
    have hdig : renyiDigit₁ N ((renyiMap N)^[n] p.1) = (renyiNatDigit N (n + 1) p.1 : ℕ∞) := by
      have h0 : renyiDigit N (n + 1) p.1 = renyiDigit₁ N ((renyiMap N)^[n] p.1) := by
        rw [renyiDigit_def, Nat.add_sub_cancel]
      rw [← h0, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp₁)]
    rw [hdig, renyiExtBranch_coe,
      renyiWordState_succ_init N p.2 (fun k : Fin (n + 1) ↦ renyiNatDigit N (k.1 + 1) p.1)]
    rfl
/-- Backward iteration formula $((\overline{R}_N)^{-1})^n(x, y) = (s^x_{N, n}(a_1(y), \ldots,
a_n(y)), R_N^n(y))$ for $p_2 \neq 1$. -/
theorem iterate_renyiNatExtInv_of_ne_one (N n : ℕ) {p : I × I} (hp₂ : p.2 ≠ 1) :
    (renyiNatExtInv N)^[n] p =
      (renyiWordState N p.1 (fun k : Fin n ↦ renyiNatDigit N (k.1 + 1) p.2),
       (renyiMap N)^[n] p.2) := by
  have hsc : Function.Semiconj Prod.swap (renyiNatExt N) (renyiNatExtInv N) := fun q ↦ by
    simp [renyiNatExtInv_eq_swap_comp]
  have hswap : (renyiNatExtInv N)^[n] p = Prod.swap ((renyiNatExt N)^[n] (Prod.swap p)) := by
    simpa using (hsc.iterate_right n (Prod.swap p)).symm
  rw [hswap, iterate_renyiNatExt_of_ne_one N n hp₂]; rfl
private lemma reverse_ofFn_succ_eq {m : ℕ} (f : ℕ → ℕ) :
    (List.ofFn (fun k : Fin m ↦ f (k.1 + 1))).reverse =
      List.ofFn (fun k : Fin m ↦ f (m - k.1)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.reverse_cons, Fin.val_zero, zero_add]
    have h1 : (List.ofFn fun i : Fin m ↦ f (i.succ.1 + 1)) =
        List.ofFn fun i : Fin m ↦ f ((i.1 + 1) + 1) := rfl
    rw [h1, ih (fun r ↦ f (r + 1)), List.ofFn_succ', List.concat_eq_append]
    refine congr_arg₂ (· ++ ·) (congr_arg List.ofFn (funext fun i ↦ ?_)) (by simp)
    simp only [Fin.val_castSucc]; congr 1; have hi := i.isLt; omega
private lemma renyiWordState_eq_renyiFiniteEval_split (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (z : I)
    (f : ℕ → ℕ) :
    renyiWordState N z (fun k : Fin n ↦ f (k.1 + 1)) =
      renyiFiniteEval N (List.ofFn (fun k : Fin (n - 1) ↦ f (n - k.1)))
        (renyiBranch N (f 1) z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [renyiWordState_eq_renyiFiniteEval_reverse, List.ofFn_succ, List.reverse_cons,
    Fin.val_zero, zero_add]
  have h1 : (List.ofFn fun i : Fin m ↦ f (i.succ.1 + 1)) =
      List.ofFn fun i : Fin m ↦ f ((i.1 + 1) + 1) := rfl
  rw [h1, reverse_ofFn_succ_eq (fun r ↦ f (r + 1)), renyiFiniteEval_append,
    renyiFiniteEval_cons, renyiFiniteEval_nil]
  exact congr_arg (fun L ↦ renyiFiniteEval N L (renyiBranch N (f 1) z))
    (congr_arg List.ofFn (funext fun k ↦ congr_arg f (by omega)))
/-- Finite continued fraction form of $(\overline{R}_N)^n(x, y)$: for $1 \le n$ and $p_1 \neq 1$,
the second coordinate equals $[a_n(p_1), \ldots, a_2(p_1), a_1(p_1) + p_2 - 1]_R$. -/
theorem iterate_renyiNatExt_eq_renyiFiniteEval (N : ℕ) {n : ℕ} (hn : 1 ≤ n) {p : I × I}
    (hp₁ : p.1 ≠ 1) :
    (renyiNatExt N)^[n] p =
      ((renyiMap N)^[n] p.1,
       renyiFiniteEval N (List.ofFn (fun k : Fin (n - 1) ↦ renyiNatDigit N (n - k.1) p.1))
         (renyiBranch N (renyiNatDigit N 1 p.1) p.2)) := by
  rw [iterate_renyiNatExt_of_ne_one N n hp₁,
    renyiWordState_eq_renyiFiniteEval_split N hn p.2 (fun r ↦ renyiNatDigit N r p.1)]
/-- Finite continued fraction form of $((\overline{R}_N)^{-1})^n(x, y)$: for $1 \le n$ and
$p_2 \neq 1$, the first coordinate equals
$[a_n(p_2), \ldots, a_2(p_2), a_1(p_2) + p_1 - 1]_R$. -/
theorem iterate_renyiNatExtInv_eq_renyiFiniteEval (N : ℕ) {n : ℕ} (hn : 1 ≤ n) {p : I × I}
    (hp₂ : p.2 ≠ 1) :
    (renyiNatExtInv N)^[n] p =
      (renyiFiniteEval N (List.ofFn (fun k : Fin (n - 1) ↦ renyiNatDigit N (n - k.1) p.2))
         (renyiBranch N (renyiNatDigit N 1 p.2) p.1),
       (renyiMap N)^[n] p.2) := by
  rw [iterate_renyiNatExtInv_of_ne_one N n hp₂,
    renyiWordState_eq_renyiFiniteEval_split N hn p.1 (fun r ↦ renyiNatDigit N r p.2)]
/-- Signed integer powers $(\overline{R}_N)^l : I \times I \to I \times I$ for $l \in \mathbb{Z}$,
iterating `renyiNatExt N` for $0 \le l$ and `renyiNatExtInv N` for $l < 0$. -/
@[nolint defsWithUnderscore]
def renyiNatExtZPow (N : ℕ) : ℤ → I × I → I × I
  | Int.ofNat m => (renyiNatExt N)^[m]
  | Int.negSucc m => (renyiNatExtInv N)^[m + 1]
theorem renyiNatExtZPow_def (N : ℕ) (l : ℤ) :
    renyiNatExtZPow N l = match l with
      | Int.ofNat m => (renyiNatExt N)^[m]
      | Int.negSucc m => (renyiNatExtInv N)^[m + 1] := by cases l <;> rfl
@[simp, grind =] theorem renyiNatExtZPow_zero (N : ℕ) (p : I × I) :
    renyiNatExtZPow N 0 p = p := by rw [renyiNatExtZPow_def]; rfl
@[simp, grind =] theorem renyiNatExtZPow_one (N : ℕ) (p : I × I) :
    renyiNatExtZPow N 1 p = renyiNatExt N p := by rw [renyiNatExtZPow_def]; rfl
@[simp, grind =] theorem renyiNatExtZPow_neg_one (N : ℕ) (p : I × I) :
    renyiNatExtZPow N (-1) p = renyiNatExtInv N p := by rw [renyiNatExtZPow_def]; rfl
@[simp, grind =] theorem renyiNatExtZPow_natCast (N m : ℕ) (p : I × I) :
    renyiNatExtZPow N (m : ℤ) p = (renyiNatExt N)^[m] p := by rw [renyiNatExtZPow_def]
theorem renyiNatExtZPow_negSucc (N m : ℕ) (p : I × I) :
    renyiNatExtZPow N (Int.negSucc m) p = (renyiNatExtInv N)^[m + 1] p := by
  rw [renyiNatExtZPow_def]
theorem renyiNatExtZPow_neg_natCast (N m : ℕ) (p : I × I) :
    renyiNatExtZPow N (-(m : ℤ)) p = (renyiNatExtInv N)^[m] p := by
  cases m with
  | zero => simp
  | succ m => exact renyiNatExtZPow_negSucc N m p
/-- `renyiNatExtZPow N l` is Borel measurable on $I \times I$ for every $l \in \mathbb{Z}$. -/
@[fun_prop] theorem measurable_renyiNatExtZPow (N : ℕ) (l : ℤ) :
    Measurable (renyiNatExtZPow N l) := by
  rw [renyiNatExtZPow_def]
  cases l with
  | ofNat m => exact (measurable_renyiNatExt N).iterate m
  | negSucc m => exact (measurable_renyiNatExtInv N).iterate (m + 1)
private lemma coe_zpow_renyiNatExtEquivIco {N : ℕ} (hN : 1 ≤ N) (l : ℤ)
    (q : {x : I // x ≠ 1} × {x : I // x ≠ 1}) :
    (let r := ((renyiNatExtEquivIco hN : Equiv.Perm _) ^ l) q; (r.1.1, r.2.1)) =
      renyiNatExtZPow N l (q.1.1, q.2.1) := by
  let emb : ({x : I // x ≠ 1} × {x : I // x ≠ 1}) → I × I := fun r ↦ (r.1.1, r.2.1)
  change emb (((renyiNatExtEquivIco hN : Equiv.Perm _) ^ l) q) = renyiNatExtZPow N l (emb q)
  cases l with
  | ofNat m =>
    have hsc : Function.Semiconj emb (renyiNatExtEquivIco hN) (renyiNatExt N) := fun _ ↦ rfl
    change emb (((renyiNatExtEquivIco hN : Equiv.Perm _) ^ m) q) = (renyiNatExt N)^[m] (emb q)
    rw [Equiv.Perm.coe_pow]; exact hsc.iterate_right m q
  | negSucc m =>
    have hsc : Function.Semiconj emb (renyiNatExtEquivIco hN).symm (renyiNatExtInv N) :=
      fun _ ↦ rfl
    change emb (((renyiNatExtEquivIco hN : Equiv.Perm _) ^ Int.negSucc m) q) =
      (renyiNatExtInv N)^[m + 1] (emb q)
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow]
    exact hsc.iterate_right (m + 1) q
/-- For $1 \le N$ and $p_1 \neq 1$, $p_2 \neq 1$, the first coordinate of `renyiNatExtZPow N l p`
never equals $1$. -/
theorem fst_renyiNatExtZPow_ne_one {N : ℕ} (hN : 1 ≤ N) (l : ℤ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) : (renyiNatExtZPow N l p).1 ≠ 1 := by
  let q : {x : I // x ≠ 1} × {x : I // x ≠ 1} := (⟨p.1, hp₁⟩, ⟨p.2, hp₂⟩)
  have h := congr_arg Prod.fst (coe_zpow_renyiNatExtEquivIco hN l q).symm
  rw [show (q.1.1, q.2.1) = p from Prod.eta p] at h; rw [h]
  exact (((renyiNatExtEquivIco hN : Equiv.Perm _) ^ l) q).1.2
/-- For $1 \le N$ and $p_1 \neq 1$, $p_2 \neq 1$, the second coordinate of `renyiNatExtZPow N l p`
never equals $1$. -/
theorem snd_renyiNatExtZPow_ne_one {N : ℕ} (hN : 1 ≤ N) (l : ℤ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) : (renyiNatExtZPow N l p).2 ≠ 1 := by
  let q : {x : I // x ≠ 1} × {x : I // x ≠ 1} := (⟨p.1, hp₁⟩, ⟨p.2, hp₂⟩)
  have h := congr_arg Prod.snd (coe_zpow_renyiNatExtEquivIco hN l q).symm
  rw [show (q.1.1, q.2.1) = p from Prod.eta p] at h; rw [h]
  exact (((renyiNatExtEquivIco hN : Equiv.Perm _) ^ l) q).2.2
/-- Group homomorphism law $(\overline{R}_N)^{l_1 + l_2}(p) =
(\overline{R}_N)^{l_1}((\overline{R}_N)^{l_2}(p))$ on $[0, 1) \times [0, 1)$ for $1 \le N$. -/
theorem renyiNatExtZPow_add {N : ℕ} (hN : 1 ≤ N) (l₁ l₂ : ℤ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiNatExtZPow N (l₁ + l₂) p = renyiNatExtZPow N l₁ (renyiNatExtZPow N l₂ p) := by
  let q : {x : I // x ≠ 1} × {x : I // x ≠ 1} := (⟨p.1, hp₁⟩, ⟨p.2, hp₂⟩)
  have h1 := (coe_zpow_renyiNatExtEquivIco hN (l₁ + l₂) q).symm
  have h2 := coe_zpow_renyiNatExtEquivIco hN l₁
    (((renyiNatExtEquivIco hN : Equiv.Perm _) ^ l₂) q)
  have h3 := coe_zpow_renyiNatExtEquivIco hN l₂ q
  rw [show (q.1.1, q.2.1) = p from Prod.eta p] at h1 h3
  rw [h1, zpow_add, Equiv.Perm.mul_apply, h2, h3]

/-! ### 2. Extended Invariant Measure $\overline{\rho}_N$, Disintegration, Marginals, Invariance -/

/-- Density $(\log(N / (N - 1)))^{-1} \cdot N / (N - (1 - x)(1 - y))^2$ of the extended invariant
measure $\overline{\rho}_N$. -/
@[nolint defsWithUnderscore]
def renyiExtDensity (N : ℕ) (x y : ℝ) : ℝ :=
  (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ * ((N : ℝ) / ((N : ℝ) - (1 - x) * (1 - y)) ^ 2)
theorem renyiExtDensity_def (N : ℕ) (x y : ℝ) :
    renyiExtDensity N x y =
      (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
        ((N : ℝ) / ((N : ℝ) - (1 - x) * (1 - y)) ^ 2) := by rfl
/-- Symmetry $\overline{\nu}_N(x, y) = \overline{\nu}_N(y, x)$ of `renyiExtDensity`. -/
theorem renyiExtDensity_comm (N : ℕ) (x y : ℝ) :
    renyiExtDensity N x y = renyiExtDensity N y x := by
  simp only [renyiExtDensity_def, mul_comm (1 - x) (1 - y)]
/-- Extended invariant measure $\overline{\rho}_N$ on $I \times I$ with density
`renyiExtDensity N` with respect to product Lebesgue measure. -/
@[nolint defsWithUnderscore]
def renyiExtMeasure (N : ℕ) : Measure (I × I) :=
  (volume : Measure (I × I)).withDensity
    (fun p : I × I ↦ ENNReal.ofReal (renyiExtDensity N (p.1 : ℝ) (p.2 : ℝ)))
theorem renyiExtMeasure_def (N : ℕ) :
    renyiExtMeasure N = (volume : Measure (I × I)).withDensity
      (fun p : I × I ↦ ENNReal.ofReal (renyiExtDensity N (p.1 : ℝ) (p.2 : ℝ))) := by rfl
private lemma measurable_renyiExtDensity_uncurry (N : ℕ) :
    Measurable (fun p : I × I ↦ ENNReal.ofReal (renyiExtDensity N (p.1 : ℝ) (p.2 : ℝ))) := by
  simp_rw [renyiExtDensity_def]
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.div
    ((measurable_const.sub (((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).mul
      (measurable_const.sub (measurable_subtype_coe.comp measurable_snd))))).pow_const 2)))
/-- Coordinate swap preserves `renyiExtMeasure N` for every $N \in \mathbb{N}$. -/
theorem measurePreserving_swap_renyiExtMeasure (N : ℕ) :
    MeasurePreserving Prod.swap (renyiExtMeasure N) (renyiExtMeasure N) := by
  refine ⟨measurable_swap, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_swap hs, renyiExtMeasure_def,
    withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving Prod.swap
      ((volume : Measure I).prod (volume : Measure I))
      ((volume : Measure I).prod (volume : Measure I)) := Measure.measurePreserving_swap
  have hmp' : MeasurePreserving Prod.swap
      (volume : Measure (I × I)) (volume : Measure (I × I)) := by
    rwa [Measure.volume_eq_prod I I]
  have hcomp := setLIntegral_map (μ := (volume : Measure (I × I))) hs
    (measurable_renyiExtDensity_uncurry N) measurable_swap
  rw [hmp'.map_eq] at hcomp; rw [hcomp]
  exact setLIntegral_congr_fun (measurable_swap hs) fun p _ ↦ by simp [renyiExtDensity_comm]
/-- The upper boundary $\{p \in I \times I \mid p_1 = 1 \vee p_2 = 1\}$ has `renyiExtMeasure N`
measure zero. -/
@[simp, grind =] theorem renyiExtMeasure_fst_eq_one_or_snd_eq_one (N : ℕ) :
    (renyiExtMeasure N) {p : I × I | p.1 = 1 ∨ p.2 = 1} = 0 := by
  have hset : {p : I × I | p.1 = 1 ∨ p.2 = 1} =
      ({(1 : I)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(1 : I)}) := by ext ⟨x, y⟩; simp
  have hvol1 : (volume : Measure (I × I)) ({(1 : I)} ×ˢ Set.univ) = 0 := by
    rw [Measure.volume_eq_prod I I, Measure.prod_prod]; simp
  have hvol2 : (volume : Measure (I × I)) (Set.univ ×ˢ {(1 : I)}) = 0 := by
    rw [Measure.volume_eq_prod I I, Measure.prod_prod]; simp
  rw [hset, renyiExtMeasure_def]
  have hac := withDensity_absolutelyContinuous (volume : Measure (I × I))
    (fun p : I × I ↦ ENNReal.ofReal (renyiExtDensity N (p.1 : ℝ) (p.2 : ℝ)))
  have hle : (volume.withDensity
      (fun p : I × I ↦ ENNReal.ofReal (renyiExtDensity N (p.1 : ℝ) (p.2 : ℝ))))
      ({(1 : I)} ×ˢ Set.univ ∪ Set.univ ×ˢ {(1 : I)}) ≤ 0 :=
    (measure_union_le _ _).trans_eq (by rw [hac hvol1, hac hvol2, add_zero])
  exact nonpos_iff_eq_zero.1 hle
/-- Almost every point under `renyiExtMeasure N` lies in $[0, 1) \times [0, 1)$. -/
theorem ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure (N : ℕ) :
    ∀ᵐ p ∂(renyiExtMeasure N), p.1 ≠ 1 ∧ p.2 ≠ 1 := by
  rw [ae_iff]
  have heq : {p : I × I | ¬(p.1 ≠ 1 ∧ p.2 ≠ 1)} = {p : I × I | p.1 = 1 ∨ p.2 = 1} := by
    ext p; simp only [Set.mem_ofPred_eq, not_and_or, not_not]
  rw [heq, renyiExtMeasure_fst_eq_one_or_snd_eq_one]
/-- Almost everywhere left-inverse law
$(\overline{R}_N)^{-1} \circ \overline{R}_N =_{\mathrm{a.e.}} \mathrm{id}$ under `renyiExtMeasure N`
for $1 \le N$. -/
theorem renyiNatExtInv_comp_renyiNatExt_ae {N : ℕ} (hN : 1 ≤ N) :
    renyiNatExtInv N ∘ renyiNatExt N =ᵐ[renyiExtMeasure N] id :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiNatExtInv_renyiNatExt hN hp.1 hp.2
/-- Almost everywhere right-inverse law
$\overline{R}_N \circ (\overline{R}_N)^{-1} =_{\mathrm{a.e.}} \mathrm{id}$ under `renyiExtMeasure N`
for $1 \le N$. -/
theorem renyiNatExt_comp_renyiNatExtInv_ae {N : ℕ} (hN : 1 ≤ N) :
    renyiNatExt N ∘ renyiNatExtInv N =ᵐ[renyiExtMeasure N] id :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiNatExt_renyiNatExtInv hN hp.1 hp.2
/-- Almost everywhere group law $(\overline{R}_N)^{l_1 + l_2} =_{\mathrm{a.e.}}
(\overline{R}_N)^{l_1} \circ (\overline{R}_N)^{l_2}$ under `renyiExtMeasure N` for $1 \le N$. -/
theorem renyiNatExtZPow_add_ae {N : ℕ} (hN : 1 ≤ N) (l₁ l₂ : ℤ) :
    renyiNatExtZPow N (l₁ + l₂) =ᵐ[renyiExtMeasure N]
      renyiNatExtZPow N l₁ ∘ renyiNatExtZPow N l₂ :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiNatExtZPow_add hN l₁ l₂ hp.1 hp.2
private lemma log_div_pred_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
private lemma renyiCondDenom_pos {N : ℕ} (hN : 2 ≤ N) {t x : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (N : ℝ) - (1 - x) * (1 - t) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [ht.1, ht.2, hx.1, hx.2]
private lemma renyiExtDensity_eq_mul_renyiCondDensity {N : ℕ} (hN : 2 ≤ N) (t y : I) :
    renyiExtDensity N (t : ℝ) (y : ℝ) =
      renyiDensity N (t : ℝ) * renyiCondDensity N (t : ℝ) (y : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_pos : (t : ℝ) + (N : ℝ) - 1 ≠ 0 := by linarith [t.2.1]
  rw [renyiExtDensity_def, renyiDensity_def, renyiCondDensity_def,
    mul_comm (1 - (y : ℝ)) (1 - (t : ℝ))]
  field_simp; ring
private lemma measurable_renyiDensity_ofReal (N : ℕ) :
    Measurable fun t : I ↦ ENNReal.ofReal (renyiDensity N (t : ℝ)) := by
  simp_rw [renyiDensity_def]
  exact ENNReal.measurable_ofReal.comp (measurable_const.div
    ((measurable_subtype_coe.add measurable_const).sub measurable_const))
private lemma measurable_renyiCondMeasure_apply (N : ℕ) {B : Set I} (hB : MeasurableSet B) :
    Measurable fun t : I ↦ (renyiCondMeasure N t) B := by
  have hjoint : Measurable fun p : I × I ↦
      ENNReal.ofReal (renyiCondDensity N (p.1 : ℝ) (p.2 : ℝ)) := by
    simp_rw [renyiCondDensity_def]
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (measurable_const.add (measurable_subtype_coe.comp measurable_fst))).div
      ((measurable_const.sub (((measurable_const.sub
        (measurable_subtype_coe.comp measurable_snd)).mul
        (measurable_const.sub (measurable_subtype_coe.comp measurable_fst))))).pow_const 2))
  have heq : (fun t : I ↦ (renyiCondMeasure N t) B) =
      fun t : I ↦ ∫⁻ y in B, ENNReal.ofReal (renyiCondDensity N (t : ℝ) (y : ℝ)) ∂volume :=
    funext fun t ↦ by rw [renyiCondMeasure_def, withDensity_apply _ hB]
  rw [heq]; exact hjoint.lintegral_prod_right'
/-- First-coordinate Doeblin disintegration $\overline{\rho}_N(A \times B) =
\int^-_{t \in A} \rho^t_N(B)\,\mathrm{d}\rho_N(t)$ for $2 \le N$ and Borel $A, B \subseteq I$. -/
theorem renyiExtMeasure_prod_eq_lintegral_fst {N : ℕ} (hN : 2 ≤ N) {A B : Set I}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (renyiExtMeasure N) (A ×ˢ B) = ∫⁻ t in A, (renyiCondMeasure N t) B ∂(renyiMeasure N) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [renyiExtMeasure_def, withDensity_apply _ (hA.prod hB), Measure.volume_eq_prod I I,
    setLIntegral_prod _ (measurable_renyiExtDensity_uncurry N).aemeasurable,
    renyiMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_renyiDensity_ofReal N) (measurable_renyiCondMeasure_apply N hB) hA]
  refine setLIntegral_congr_fun hA fun t _ ↦ ?_
  have hcm : Measurable fun y : I ↦ ENNReal.ofReal (renyiCondDensity N (t : ℝ) (y : ℝ)) := by
    simp_rw [renyiCondDensity_def]
    exact ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.sub
      ((measurable_const.sub measurable_subtype_coe).mul measurable_const)).pow_const 2))
  have hd_nn : 0 ≤ renyiDensity N (t : ℝ) := by
    rw [renyiDensity_def]
    exact div_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le) (by linarith [t.2.1])
  rw [Pi.mul_apply, renyiCondMeasure_def, withDensity_apply _ hB, ← lintegral_const_mul _ hcm]
  exact lintegral_congr fun y ↦ by
    rw [← ENNReal.ofReal_mul hd_nn, renyiExtDensity_eq_mul_renyiCondDensity hN t y]
/-- Second-coordinate Doeblin disintegration $\overline{\rho}_N(A \times B) =
\int^-_{u \in B} \rho^u_N(A)\,\mathrm{d}\rho_N(u)$ for $2 \le N$ and Borel $A, B \subseteq I$. -/
theorem renyiExtMeasure_prod_eq_lintegral_snd {N : ℕ} (hN : 2 ≤ N) {A B : Set I}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (renyiExtMeasure N) (A ×ˢ B) = ∫⁻ u in B, (renyiCondMeasure N u) A ∂(renyiMeasure N) := by
  have hsw : A ×ˢ B = Prod.swap ⁻¹' (B ×ˢ A) := by
    ext ⟨x, y⟩; simp only [Set.mem_prod, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap]
    exact and_comm
  rw [hsw, (measurePreserving_swap_renyiExtMeasure N).measure_preimage
    (hB.prod hA).nullMeasurableSet, renyiExtMeasure_prod_eq_lintegral_fst hN hB hA]
/-- First-coordinate marginal identity $\overline{\rho}_N(A \times I) = \rho_N(A)$ for $2 \le N$
and Borel $A \subseteq I$. -/
@[simp, grind =] theorem renyiExtMeasure_prod_univ {N : ℕ} (hN : 2 ≤ N) {A : Set I}
    (hA : MeasurableSet A) :
    (renyiExtMeasure N) (A ×ˢ Set.univ) = renyiMeasure N A := by
  rw [renyiExtMeasure_prod_eq_lintegral_fst hN hA MeasurableSet.univ]
  have h1 : ∀ t : I, (renyiCondMeasure N t) Set.univ = 1 := fun t ↦
    @measure_univ _ _ _ (isProbabilityMeasure_renyiCondMeasure hN t)
  simp [h1]
/-- Second-coordinate marginal identity $\overline{\rho}_N(I \times A) = \rho_N(A)$ for $2 \le N$
and Borel $A \subseteq I$. -/
@[simp, grind =] theorem renyiExtMeasure_univ_prod {N : ℕ} (hN : 2 ≤ N) {A : Set I}
    (hA : MeasurableSet A) :
    (renyiExtMeasure N) (Set.univ ×ˢ A) = renyiMeasure N A := by
  rw [renyiExtMeasure_prod_eq_lintegral_snd hN MeasurableSet.univ hA]
  have h1 : ∀ u : I, (renyiCondMeasure N u) Set.univ = 1 := fun u ↦
    @measure_univ _ _ _ (isProbabilityMeasure_renyiCondMeasure hN u)
  simp [h1]
/-- For $2 \le N$, `renyiExtMeasure N` is a probability measure on $I \times I$. -/
theorem isProbabilityMeasure_renyiExtMeasure {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (renyiExtMeasure N) where
  measure_univ := by
    have := isProbabilityMeasure_renyiMeasure hN
    rw [← Set.univ_prod_univ, renyiExtMeasure_prod_univ hN MeasurableSet.univ, measure_univ]
/-- Pushforward of `renyiExtMeasure N` along `Prod.fst` equals `renyiMeasure N` for $2 \le N$. -/
theorem map_fst_renyiExtMeasure {N : ℕ} (hN : 2 ≤ N) :
    (renyiExtMeasure N).map Prod.fst = renyiMeasure N :=
  Measure.ext fun A hA ↦ by
    rw [Measure.map_apply measurable_fst hA,
      show Prod.fst ⁻¹' A = A ×ˢ Set.univ by ext ⟨x, y⟩; simp, renyiExtMeasure_prod_univ hN hA]
/-- Pushforward of `renyiExtMeasure N` along `Prod.snd` equals `renyiMeasure N` for $2 \le N$. -/
theorem map_snd_renyiExtMeasure {N : ℕ} (hN : 2 ≤ N) :
    (renyiExtMeasure N).map Prod.snd = renyiMeasure N :=
  Measure.ext fun A hA ↦ by
    rw [Measure.map_apply measurable_snd hA,
      show Prod.snd ⁻¹' A = Set.univ ×ˢ A by ext ⟨x, y⟩; simp, renyiExtMeasure_univ_prod hN hA]
@[simp, grind =] theorem renyiExtMeasure_real_prod_univ {N : ℕ} (hN : 2 ≤ N) {A : Set I}
    (hA : MeasurableSet A) :
    (renyiExtMeasure N).real (A ×ˢ Set.univ) = (renyiMeasure N).real A := by
  simp [measureReal_def, renyiExtMeasure_prod_univ hN hA]
@[simp, grind =] theorem renyiExtMeasure_real_univ_prod {N : ℕ} (hN : 2 ≤ N) {A : Set I}
    (hA : MeasurableSet A) :
    (renyiExtMeasure N).real (Set.univ ×ˢ A) = (renyiMeasure N).real A := by
  simp [measureReal_def, renyiExtMeasure_univ_prod hN hA]
/-- Real-valued first-coordinate disintegration $\overline{\rho}_N(A \times B) =
\int_{t \in A} \rho^t_N(B)\,\mathrm{d}\rho_N(t)$ for $2 \le N$ and Borel $A, B \subseteq I$. -/
theorem renyiExtMeasure_real_prod_eq_integral_fst {N : ℕ} (hN : 2 ≤ N) {A B : Set I}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (renyiExtMeasure N).real (A ×ˢ B) =
      ∫ t in A, (renyiCondMeasure N t).real B ∂(renyiMeasure N) := by
  have hlt : ∀ᵐ t ∂(renyiMeasure N).restrict A, (renyiCondMeasure N t) B < ⊤ :=
    Eventually.of_forall fun t ↦ by
      have := isProbabilityMeasure_renyiCondMeasure hN t
      exact measure_lt_top (renyiCondMeasure N t) B
  simp_rw [measureReal_def]
  rw [renyiExtMeasure_prod_eq_lintegral_fst hN hA hB,
    integral_toReal (measurable_renyiCondMeasure_apply N hB).aemeasurable hlt]
/-- Real-valued second-coordinate disintegration $\overline{\rho}_N(A \times B) =
\int_{u \in B} \rho^u_N(A)\,\mathrm{d}\rho_N(u)$ for $2 \le N$ and Borel $A, B \subseteq I$. -/
theorem renyiExtMeasure_real_prod_eq_integral_snd {N : ℕ} (hN : 2 ≤ N) {A B : Set I}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (renyiExtMeasure N).real (A ×ˢ B) =
      ∫ u in B, (renyiCondMeasure N u).real A ∂(renyiMeasure N) := by
  have hlt : ∀ᵐ u ∂(renyiMeasure N).restrict B, (renyiCondMeasure N u) A < ⊤ :=
    Eventually.of_forall fun u ↦ by
      have := isProbabilityMeasure_renyiCondMeasure hN u
      exact measure_lt_top (renyiCondMeasure N u) A
  simp_rw [measureReal_def]
  rw [renyiExtMeasure_prod_eq_lintegral_snd hN hA hB,
    integral_toReal (measurable_renyiCondMeasure_apply N hA).aemeasurable hlt]
private lemma withDensity_unitInterval_Icc_eq_of_hasDerivAt {f F : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (f y) y) (a b : I) (hab : a ≤ b) :
    ((volume : Measure I).withDensity (fun x : I ↦ ENNReal.ofReal (f (x : ℝ)))) (Set.Icc a b) =
      ENNReal.ofReal (F (b : ℝ) - F (a : ℝ)) := by
  have habR : (a : ℝ) ≤ (b : ℝ) := hab
  have hsub : Set.Icc (a : ℝ) (b : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc a.2.1 b.2.2
  have hpre : ((↑) : I → ℝ) ⁻¹' Set.Icc (a : ℝ) (b : ℝ) = Set.Icc a b := by
    ext x; simp [← Subtype.coe_le_coe]
  rw [withDensity_apply _ measurableSet_Icc, ← hpre]
  change ∫⁻ x in ((↑) : I → ℝ) ⁻¹' Set.Icc (a : ℝ) (b : ℝ),
    (ENNReal.ofReal ∘ f) (x : ℝ) ∂volume = _
  rw [← setLIntegral_map measurableSet_Icc (ENNReal.measurable_ofReal.comp hf_meas)
      measurable_subtype_coe, unitInterval.measurePreserving_coe.map_eq,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
  dsimp only [Function.comp_def]
  have hint : IntegrableOn f (Set.Icc (a : ℝ) (b : ℝ)) volume :=
    (hf_cont.mono hsub).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (a : ℝ) (b : ℝ))] f :=
    (ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hf_nonneg y (hsub hy)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le habR]
  have hF_uIcc : ∀ y ∈ Set.uIcc (a : ℝ) (b : ℝ), HasDerivAt F (f y) y := by
    rw [Set.uIcc_of_le habR]; exact fun y hy ↦ hF y (hsub hy)
  exact congr_arg ENNReal.ofReal (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_uIcc
    ((hf_cont.mono hsub).intervalIntegrable_of_Icc habR))
private lemma ext_of_Iic_prod_Iic {μ ν : Measure (I × I)} [IsFiniteMeasure μ]
    (h : ∀ x y : I, μ (Set.Iic x ×ˢ Set.Iic y) = ν (Set.Iic x ×ˢ Set.Iic y)) : μ = ν := by
  have hrect_y : ∀ (A : Set I) (y : I), MeasurableSet A →
      μ (A ×ˢ Set.Iic y) = ν (A ×ˢ Set.Iic y) := fun A y hA ↦ by
    let μ₁ : Measure I := (μ.restrict (Set.univ ×ˢ Set.Iic y)).map Prod.fst
    let ν₁ : Measure I := (ν.restrict (Set.univ ×ˢ Set.Iic y)).map Prod.fst
    have hfin : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
    have heq : μ₁ = ν₁ := Measure.ext_of_Iic μ₁ ν₁ fun x ↦ by
      simp only [μ₁, ν₁, Measure.map_apply measurable_fst measurableSet_Iic,
        Measure.restrict_apply (measurable_fst measurableSet_Iic)]
      have hset : Prod.fst ⁻¹' Set.Iic x ∩ (Set.univ ×ˢ Set.Iic y) = Set.Iic x ×ˢ Set.Iic y := by
        ext ⟨u, v⟩; simp
      rw [hset, h x y]
    have happ := congr_arg (fun m : Measure I ↦ m A) heq
    simp only [μ₁, ν₁, Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (measurable_fst hA)] at happ
    have hset : Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ Set.Iic y) = A ×ˢ Set.Iic y := by ext ⟨u, v⟩; simp
    rwa [hset] at happ
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  let μ₂ : Measure I := (μ.restrict (A ×ˢ Set.univ)).map Prod.snd
  let ν₂ : Measure I := (ν.restrict (A ×ˢ Set.univ)).map Prod.snd
  have hfin : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
  have heq : μ₂ = ν₂ := Measure.ext_of_Iic μ₂ ν₂ fun y ↦ by
    simp only [μ₂, ν₂, Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurable_snd measurableSet_Iic)]
    have hset : Prod.snd ⁻¹' Set.Iic y ∩ (A ×ˢ Set.univ) = A ×ˢ Set.Iic y := by
      ext ⟨u, v⟩; simp [and_comm]
    rw [hset, hrect_y A y hA]
  have happ := congr_arg (fun m : Measure I ↦ m B) heq
  simp only [μ₂, ν₂, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB)] at happ
  have hset : Prod.snd ⁻¹' B ∩ (A ×ˢ Set.univ) = A ×ˢ B := by ext ⟨u, v⟩; simp [and_comm]
  rwa [hset] at happ
private lemma renyiExtMeasure_real_Iic_prod_Iic {N : ℕ} (hN : 2 ≤ N) (x y : I) :
    (renyiExtMeasure N).real (Set.Iic x ×ˢ Set.Iic y) =
      (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
        Real.log ((((x : ℝ) + (N : ℝ) - 1) * ((y : ℝ) + (N : ℝ) - 1)) /
          (((N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - (y : ℝ))))) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hxN_pos : (0 : ℝ) < (x : ℝ) + (N : ℝ) - 1 := by linarith [x.2.1]
  have hyN_pos : (0 : ℝ) < (y : ℝ) + (N : ℝ) - 1 := by linarith [y.2.1]
  have hden_xy : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - (y : ℝ)) := renyiCondDenom_pos hN y.2 x.2
  set c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ with hc_def
  let f : ℝ → ℝ := fun v ↦
    c * ((N : ℝ) * (x : ℝ) / ((v + (N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - v))))
  let F : ℝ → ℝ := fun v ↦
    c * (Real.log ((v + (N : ℝ) - 1) / ((N : ℝ) - 1)) -
      Real.log (((N : ℝ) - (1 - (x : ℝ)) * (1 - v)) / ((x : ℝ) + (N : ℝ) - 1)))
  have hf_meas : Measurable f :=
    measurable_const.mul (measurable_const.div
      (((measurable_id.add measurable_const).sub measurable_const).mul
        (measurable_const.sub (measurable_const.mul (measurable_const.sub measurable_id)))))
  have hf_nn : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f v := fun v hv ↦
    mul_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg N) x.2.1)
        (mul_nonneg (by linarith [hv.1]) (renyiCondDenom_pos hN hv x.2).le))
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div
      (((continuousOn_id.add continuousOn_const).sub continuousOn_const).mul
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))))
      fun v hv ↦ mul_ne_zero (by linarith [hv.1]) (renyiCondDenom_pos hN hv x.2).ne')
  have hF : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (f v) v := fun v hv ↦ by
    have hvN_pos : 0 < v + (N : ℝ) - 1 := by linarith [hv.1]
    have hdv_pos : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - v) := renyiCondDenom_pos hN hv x.2
    have hd1 : HasDerivAt (fun z : ℝ ↦ (z + (N : ℝ) - 1) / ((N : ℝ) - 1))
        (((N : ℝ) - 1)⁻¹) v := by
      simpa [add_sub_assoc] using
        ((hasDerivAt_id v).add_const ((N : ℝ) - 1)).div_const ((N : ℝ) - 1)
    have hd2 : HasDerivAt
        (fun z : ℝ ↦ ((N : ℝ) - (1 - (x : ℝ)) * (1 - z)) / ((x : ℝ) + (N : ℝ) - 1))
        ((1 - (x : ℝ)) / ((x : ℝ) + (N : ℝ) - 1)) v := by
      simpa using ((((hasDerivAt_id v).const_sub 1).const_mul (1 - (x : ℝ))).const_sub
        (N : ℝ)).div_const ((x : ℝ) + (N : ℝ) - 1)
    refine (((hd1.log (div_pos hvN_pos hN1_pos).ne').sub
      (hd2.log (div_pos hdv_pos hxN_pos).ne')).const_mul c).congr_deriv ?_
    dsimp only [f]; field_simp; ring
  have hmeas_eq : (renyiExtMeasure N) (Set.Iic x ×ˢ Set.Iic y) =
      ENNReal.ofReal (F (y : ℝ) - F ((0 : I) : ℝ)) := by
    rw [renyiExtMeasure_prod_eq_lintegral_snd hN measurableSet_Iic measurableSet_Iic,
      Iic_eq_Icc_zero y, ← withDensity_unitInterval_Icc_eq_of_hasDerivAt hf_meas hf_nn hf_cont hF
        0 y (zero_le_I y), renyiMeasure_def,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_renyiDensity_ofReal N)
        (measurable_renyiCondMeasure_apply N measurableSet_Iic) measurableSet_Icc,
      withDensity_apply _ measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    have := isProbabilityMeasure_renyiCondMeasure hN v
    have hcond : (renyiCondMeasure N v) (Set.Iic x) =
        ENNReal.ofReal ((N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (v : ℝ)))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (renyiCondMeasure N v) (Set.Iic x)),
        ← measureReal_def, renyiCondMeasure_real_Iic hN v x]
    have hd_nn : 0 ≤ renyiDensity N (v : ℝ) := by
      rw [renyiDensity_def]
      exact div_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le) (by linarith [v.2.1])
    rw [Pi.mul_apply, hcond, ← ENNReal.ofReal_mul hd_nn]; congr 1
    rw [renyiDensity_def, ← hc_def]; dsimp only [f]
    have hvN : (v : ℝ) + (N : ℝ) - 1 ≠ 0 := by linarith [v.2.1]
    have hdv : (N : ℝ) - (1 - (x : ℝ)) * (1 - (v : ℝ)) ≠ 0 := (renyiCondDenom_pos hN v.2 x.2).ne'
    field_simp
  have hF0 : F ((0 : I) : ℝ) = 0 := by
    dsimp only [F]
    rw [Set.Icc.coe_zero, zero_add, div_self hN1_pos.ne', sub_zero, mul_one,
      show (N : ℝ) - (1 - (x : ℝ)) = (x : ℝ) + (N : ℝ) - 1 by ring,
      div_self hxN_pos.ne', Real.log_one, sub_self, mul_zero]
  have hFy : F (y : ℝ) = c * Real.log ((((x : ℝ) + (N : ℝ) - 1) * ((y : ℝ) + (N : ℝ) - 1)) /
      (((N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - (y : ℝ))))) := by
    dsimp only [F]
    rw [← Real.log_div (div_pos hyN_pos hN1_pos).ne' (div_pos hden_xy hxN_pos).ne']
    congr 2; field_simp
  have harg_ge_one : 1 ≤ (((x : ℝ) + (N : ℝ) - 1) * ((y : ℝ) + (N : ℝ) - 1)) /
      (((N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - (y : ℝ)))) := by
    rw [one_le_div (mul_pos hN1_pos hden_xy), ← sub_nonneg,
      show ((x : ℝ) + (N : ℝ) - 1) * ((y : ℝ) + (N : ℝ) - 1) -
        ((N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - (y : ℝ))) =
        (N : ℝ) * (x : ℝ) * (y : ℝ) by ring]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) x.2.1) y.2.1
  rw [measureReal_def, hmeas_eq, hF0, sub_zero, hFy]
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le)
    (Real.log_nonneg harg_ge_one))
private lemma renyiExtMeasure_Icc_prod_Iic_real {N : ℕ} (hN : 2 ≤ N) {a b : I} (hab : a ≤ b)
    (w : I) :
    (renyiExtMeasure N).real (Set.Icc a b ×ˢ Set.Iic w) =
      (renyiExtMeasure N).real (Set.Iic b ×ˢ Set.Iic w) -
      (renyiExtMeasure N).real (Set.Iic a ×ˢ Set.Iic w) := by
  have := isProbabilityMeasure_renyiExtMeasure hN
  have := isProbabilityMeasure_renyiMeasure hN
  have hnull : (renyiExtMeasure N) ({a} ×ˢ Set.Iic w) = 0 :=
    nonpos_iff_eq_zero.1 ((measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans_eq
      (by rw [renyiExtMeasure_prod_univ hN (measurableSet_singleton a), measure_singleton]))
  have hsub : Set.Iic a ×ˢ Set.Iic w ⊆ Set.Iic b ×ˢ Set.Iic w :=
    Set.prod_mono_left (Set.Iic_subset_Iic.2 hab)
  have hsdiff : (Set.Iic b ×ˢ Set.Iic w) \ (Set.Iic a ×ˢ Set.Iic w) =
      Set.Ioc a b ×ˢ Set.Iic w := by
    ext ⟨u, v⟩; simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Iic, Set.mem_Ioc]; constructor
    · rintro ⟨⟨hub, hvw⟩, hn⟩; exact ⟨ ⟨lt_of_not_ge fun hua ↦ hn ⟨hua, hvw⟩, hub⟩, hvw⟩
    · rintro ⟨⟨hau, hub⟩, hvw⟩; exact ⟨⟨hub, hvw⟩, fun ⟨hua, _⟩ ↦ not_le_of_gt hau hua⟩
  have hunion : Set.Icc a b ×ˢ Set.Iic w = ({a} ×ˢ Set.Iic w) ∪ (Set.Ioc a b ×ˢ Set.Iic w) := by
    ext ⟨u, v⟩; simp only [Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨⟨hau, hub⟩, hvw⟩ ↦ (eq_or_lt_of_le hau).elim (fun h ↦ Or.inl ⟨h.symm, hvw⟩)
      (fun h ↦ Or.inr ⟨⟨h, hub⟩, hvw⟩),
      by rintro (⟨rfl, hvw⟩ | ⟨⟨hau, hub⟩, hvw⟩)
         · exact ⟨⟨le_rfl, hab⟩, hvw⟩
         · exact ⟨⟨hau.le, hub⟩, hvw⟩⟩
  have hmeas_eq : (renyiExtMeasure N) (Set.Icc a b ×ˢ Set.Iic w) =
      (renyiExtMeasure N) (Set.Ioc a b ×ˢ Set.Iic w) :=
    le_antisymm ((hunion ▸ measure_union_le _ _).trans (by rw [hnull, zero_add]))
      (measure_mono (by rw [hunion]; exact Set.subset_union_right))
  rw [measureReal_def, hmeas_eq, ← hsdiff,
    measure_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet
      (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def]
private lemma log_ratio_branch_one (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) {i : ℕ} (hi2 : (2 : ℝ) ≤ i)
    (hN2 : (2 : ℝ) ≤ N) :
    ((1 - (N : ℝ) / (x + i) + (N : ℝ) - 1) * (1 + (N : ℝ) - 1)) / (((N : ℝ) - 1) * (N : ℝ)) =
      ((N : ℝ) / ((N : ℝ) - 1)) * ((x + (i : ℝ) - 1) / (x + (i : ℝ))) := by
  have hx1 : x + i ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  field_simp; ring
private lemma log_ratio_branch_tail (N : ℕ) {x r : ℝ} (hx0 : 0 ≤ x) (hr0 : 0 ≤ r) {j : ℕ}
    (hj2 : (2 : ℝ) ≤ j) (hN2 : (2 : ℝ) ≤ N) :
    ((1 - (N : ℝ) / (x + j) + (N : ℝ) - 1) * (r + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - (1 - (1 - (N : ℝ) / (x + j))) * (1 - r))) =
      ((r + (N : ℝ) - 1) / ((N : ℝ) - 1)) * ((x + (j : ℝ) - 1) / (x + (j : ℝ) - 1 + r)) := by
  have hxj : x + j ≠ 0 := by linarith
  have hxjr : x + j - 1 + r ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hden : (N : ℝ) - (1 - (1 - (N : ℝ) / (x + j))) * (1 - r) =
      (N : ℝ) * (x + (j : ℝ) - 1 + r) / (x + j) := by field_simp; ring
  rw [hden]; field_simp; ring
private lemma log_branch_one_term (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) {i : ℕ} (hi2 : (2 : ℝ) ≤ i)
    (hN2 : (2 : ℝ) ≤ N) :
    Real.log (((1 - (N : ℝ) / (x + i) + (N : ℝ) - 1) * (1 + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * (N : ℝ))) -
      Real.log (((1 - (N : ℝ) / (i : ℝ) + (N : ℝ) - 1) * (1 + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * (N : ℝ))) =
      Real.log ((x + (i : ℝ) - 1) / ((i : ℝ) - 1)) -
        Real.log ((x + ((i + 1 : ℕ) : ℝ) - 1) / (((i + 1 : ℕ) : ℝ) - 1)) := by
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hxi1 : (0 : ℝ) < x + i - 1 := by linarith
  have hxi : (0 : ℝ) < x + i := by linarith
  have hi1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
  rw [log_ratio_branch_one N hx0 hi2 hN2,
    show (1 - (N : ℝ) / (i : ℝ) + (N : ℝ) - 1) = (1 - (N : ℝ) / (0 + i) + (N : ℝ) - 1) by simp,
    log_ratio_branch_one N le_rfl hi2 hN2, zero_add, Nat.cast_add_one, add_sub_cancel_right,
    show x + ((i : ℝ) + 1) - 1 = x + i by ring,
    Real.log_mul (div_pos hN_pos hN1_pos).ne' (div_pos hxi1 hxi).ne',
    Real.log_mul (div_pos hN_pos hN1_pos).ne' (div_pos hi1 hi0).ne',
    Real.log_div hxi1.ne' hxi.ne', Real.log_div hi1.ne' hi0.ne',
    Real.log_div hxi1.ne' hi1.ne', Real.log_div hxi.ne' hi0.ne']
  ring
private lemma log_branch_tail_term (N : ℕ) {x r : ℝ} (hx0 : 0 ≤ x) (hr0 : 0 ≤ r) {j : ℕ}
    (hj2 : (2 : ℝ) ≤ j) (hN2 : (2 : ℝ) ≤ N) :
    Real.log (((1 - (N : ℝ) / (x + j) + (N : ℝ) - 1) * (r + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - (1 - (1 - (N : ℝ) / (x + j))) * (1 - r)))) -
      Real.log (((1 - (N : ℝ) / (j : ℝ) + (N : ℝ) - 1) * (r + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - (1 - (1 - (N : ℝ) / (j : ℝ))) * (1 - r)))) =
      Real.log ((x + (j : ℝ) - 1) / (x + (j : ℝ) - 1 + r)) -
        Real.log (((j : ℝ) - 1) / ((j : ℝ) - 1 + r)) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hrN : (0 : ℝ) < r + (N : ℝ) - 1 := by linarith
  have hxj1 : (0 : ℝ) < x + j - 1 := by linarith
  have hxjr : (0 : ℝ) < x + j - 1 + r := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hjr : (0 : ℝ) < (j : ℝ) - 1 + r := by linarith
  have h0 : 1 - (N : ℝ) / (j : ℝ) = 1 - (N : ℝ) / (0 + (j : ℝ)) := by rw [zero_add]
  have hzero :
      ((1 - (N : ℝ) / (j : ℝ) + (N : ℝ) - 1) * (r + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - (1 - (1 - (N : ℝ) / (j : ℝ))) * (1 - r))) =
      ((r + (N : ℝ) - 1) / ((N : ℝ) - 1)) * (((j : ℝ) - 1) / ((j : ℝ) - 1 + r)) := by
    rw [h0]; simpa using log_ratio_branch_tail N le_rfl hr0 hj2 hN2
  rw [log_ratio_branch_tail N hx0 hr0 hj2 hN2, hzero,
    Real.log_mul (div_pos hrN hN1_pos).ne' (div_pos hxj1 hxjr).ne',
    Real.log_mul (div_pos hrN hN1_pos).ne' (div_pos hj1 hjr).ne',
    Real.log_div hxj1.ne' hxjr.ne', Real.log_div hj1.ne' hjr.ne']
  ring
private lemma finset_sum_range_sub (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k - f (k + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring
private lemma log_combine_branch_sum {N j : ℕ} (hN2 : (2 : ℝ) ≤ N) (hj : N ≤ j)
    {x y r : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y < 1) (hr0 : 0 ≤ r)
    (hy_br : y = 1 - (N : ℝ) / (r + j)) :
    (Real.log ((x + (N : ℝ) - 1) / ((N : ℝ) - 1)) -
        Real.log ((x + (j : ℝ) - 1) / ((j : ℝ) - 1))) +
      (Real.log ((x + (j : ℝ) - 1) / (x + (j : ℝ) - 1 + r)) -
        Real.log (((j : ℝ) - 1) / ((j : ℝ) - 1 + r))) =
      Real.log (((x + (N : ℝ) - 1) * (y + (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - (1 - x) * (1 - y)))) := by
  have hj2 : (2 : ℝ) ≤ j := le_trans hN2 (by exact_mod_cast hj)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hxN_pos : (0 : ℝ) < x + (N : ℝ) - 1 := by linarith
  have hyN_pos : (0 : ℝ) < y + (N : ℝ) - 1 := by linarith
  have hden_xy : 0 < (N : ℝ) - (1 - x) * (1 - y) := by nlinarith
  have hxj1 : (0 : ℝ) < x + j - 1 := by linarith
  have hxjr : (0 : ℝ) < x + j - 1 + r := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hjr : (0 : ℝ) < (j : ℝ) - 1 + r := by linarith
  have hrj_eq : r + j = (N : ℝ) / (1 - y) := by
    have h1y : 0 < 1 - y := sub_pos.2 hy1
    have hrj : 0 < r + j := by linarith
    rw [eq_div_iff h1y.ne', show 1 - y = (N : ℝ) / (r + j) by linarith, mul_div_cancel₀ _ hrj.ne']
  have hratio : ((j : ℝ) - 1 + r) / (x + (j : ℝ) - 1 + r) =
      (y + (N : ℝ) - 1) / ((N : ℝ) - (1 - x) * (1 - y)) := by
    have h1y : 1 - y ≠ 0 := (sub_pos.2 hy1).ne'
    rw [show (j : ℝ) - 1 + r = (r + j) - 1 by ring,
      show x + (j : ℝ) - 1 + r = x - 1 + (r + j) by ring, hrj_eq]
    field_simp; ring
  rw [Real.log_div hxN_pos.ne' hN1_pos.ne', Real.log_div hxj1.ne' hj1.ne',
    Real.log_div hxj1.ne' hxjr.ne', Real.log_div hj1.ne' hjr.ne',
    show (Real.log (x + (N : ℝ) - 1) - Real.log ((N : ℝ) - 1) -
        (Real.log (x + j - 1) - Real.log ((j : ℝ) - 1))) +
        (Real.log (x + j - 1) - Real.log (x + j - 1 + r) -
        (Real.log ((j : ℝ) - 1) - Real.log ((j : ℝ) - 1 + r))) =
      Real.log ((x + (N : ℝ) - 1) / ((N : ℝ) - 1)) +
        Real.log (((j : ℝ) - 1 + r) / (x + (j : ℝ) - 1 + r)) by
      rw [Real.log_div hxN_pos.ne' hN1_pos.ne', Real.log_div hjr.ne' hxjr.ne']; ring,
    hratio, ← Real.log_mul (div_pos hxN_pos hN1_pos).ne' (div_pos hyN_pos hden_xy).ne']
  congr 1; field_simp
/-- Exact invariance of `renyiExtMeasure N` under `renyiNatExt N` for $2 \le N$. -/
theorem measurePreserving_renyiNatExt {N : ℕ} (hN : 2 ≤ N) :
    MeasurePreserving (renyiNatExt N) (renyiExtMeasure N) (renyiExtMeasure N) := by
  have := isProbabilityMeasure_renyiExtMeasure hN
  have := isProbabilityMeasure_renyiMeasure hN
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hfin_map : IsFiniteMeasure ((renyiExtMeasure N).map (renyiNatExt N)) :=
    Measure.isFiniteMeasure_map _ _
  refine ⟨measurable_renyiNatExt N, ext_of_Iic_prod_Iic fun x y ↦ ?_⟩
  rw [Measure.map_apply (measurable_renyiNatExt N) (measurableSet_Iic.prod measurableSet_Iic)]
  by_cases hy1 : y = 1
  · subst hy1
    have hpre : renyiNatExt N ⁻¹' (Set.Iic x ×ˢ Set.Iic (1 : I)) =
        (renyiMap N ⁻¹' Set.Iic x) ×ˢ Set.univ := by ext ⟨u, v⟩; simp [Iic_one_eq_univ]
    rw [hpre, Iic_one_eq_univ,
      renyiExtMeasure_prod_univ hN ((measurable_renyiMap N) measurableSet_Iic),
      renyiExtMeasure_prod_univ hN measurableSet_Iic,
      (measurePreserving_renyiMap hN).measure_preimage measurableSet_Iic.nullMeasurableSet]
  · rw [← ENNReal.ofReal_toReal (measure_ne_top _ (renyiNatExt N ⁻¹' _)),
      ← ENNReal.ofReal_toReal (measure_ne_top _ (Set.Iic x ×ˢ Set.Iic y)),
      ← measureReal_def, ← measureReal_def]
    congr 1
    set j : ℕ := renyiNatDigit N 1 y
    set r : I := renyiMap N y
    have hj : N ≤ j := le_renyiNatDigit hN1 (Or.inl hy1)
    have hy_br : renyiBranch N j r = y := renyiBranch_renyiNatDigit_renyiMap hN1 hy1
    have hy_dig : renyiDigit₁ N y = (j : ℕ∞) := by
      rw [← renyiDigit_one_eq, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hy1)]
    have hy_bounds := (renyiDigit₁_eq_coe_iff hN1 hj y).1 hy_dig
    let A : ℕ → Set I := fun i ↦ {u : I | renyiDigit₁ N u = (i : ℕ∞) ∧ renyiMap N u ≤ x}
    have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
      ((measurable_renyiDigit₁ N) (measurableSet_singleton _)).inter
        ((measurable_renyiMap N) measurableSet_Iic)
    have hA_disj : Pairwise (fun i₁ i₂ : ℕ ↦ Disjoint (A i₁) (A i₂)) := fun i₁ i₂ hne ↦
      Set.disjoint_left.2 fun u hu1 hu2 ↦ hne (Nat.cast_inj.1 (hu1.1.symm.trans hu2.1))
    have hA_Icc : ∀ i, N ≤ i → ∀ w : I,
        (renyiExtMeasure N).real (A i ×ˢ Set.Iic w) =
          (renyiExtMeasure N).real (Set.Iic (renyiBranch N i x) ×ˢ Set.Iic w) -
          (renyiExtMeasure N).real (Set.Iic (renyiBranch N i 0) ×ˢ Set.Iic w) := fun i hi w ↦ by
      have hsub : A i ⊆ Set.Icc (renyiBranch N i 0) (renyiBranch N i x) := fun u ⟨hdig, hux⟩ ↦ by
        rw [← renyiBranch_renyiMap_of_renyiDigit₁_eq hN1 hdig]
        exact ⟨(strictMono_renyiBranch hN1 hi).monotone (zero_le_I _),
          (strictMono_renyiBranch hN1 hi).monotone hux⟩
      have hdiff : Set.Icc (renyiBranch N i 0) (renyiBranch N i x) \ A i ⊆
          {renyiBranch N i 1} := fun u ⟨⟨h0u, hux⟩, hnot⟩ ↦ by
        by_cases hlt1 : u < renyiBranch N i 1
        · exfalso; apply hnot
          have h0_eq : (renyiBranch N i 0 : ℝ) = 1 - (N : ℝ) / i := by
            simp [coe_renyiBranch hN1 hi]
          have h1_eq : (renyiBranch N i 1 : ℝ) = 1 - (N : ℝ) / ((i : ℝ) + 1) := by
            rw [coe_renyiBranch hN1 hi, Set.Icc.coe_one, add_comm]
          have hdig : renyiDigit₁ N u = (i : ℕ∞) := (renyiDigit₁_eq_coe_iff hN1 hi u).2
            ⟨h0_eq ▸ Subtype.coe_le_coe.2 h0u, (Subtype.coe_lt_coe.2 hlt1).trans_eq h1_eq⟩
          have hbu := renyiBranch_renyiMap_of_renyiDigit₁_eq hN1 hdig
          have hux' := hux; rw [← hbu] at hux'
          exact ⟨hdig, (strictMono_renyiBranch hN1 hi).le_iff_le.1 hux'⟩
        · exact Set.mem_singleton_iff.2 (le_antisymm
            (hux.trans ((strictMono_renyiBranch hN1 hi).monotone (le_one_I x))) (not_lt.1 hlt1))
      have hae : A i ×ˢ Set.Iic w =ᵐ[renyiExtMeasure N]
          Set.Icc (renyiBranch N i 0) (renyiBranch N i x) ×ˢ Set.Iic w := by
        rw [eventuallyEqSet_iff, ae_iff]
        have hsub2 : {p : I × I | ¬(p ∈ A i ×ˢ Set.Iic w ↔
            p ∈ Set.Icc (renyiBranch N i 0) (renyiBranch N i x) ×ˢ Set.Iic w)} ⊆
            {renyiBranch N i 1} ×ˢ Set.univ := by
          rintro ⟨u, v⟩ h; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic] at h
          by_cases hvw : v ≤ w
          · simp only [hvw, and_true] at h
            exact ⟨hdiff ⟨by by_contra hnI; exact h ⟨fun huA ↦ absurd (hsub huA) hnI,
              fun hI ↦ absurd hI hnI⟩, fun huA ↦ h ⟨fun _ ↦ hsub huA, fun _ ↦ huA⟩⟩, trivial⟩
          · exfalso; exact h (by simp [hvw])
        exact nonpos_iff_eq_zero.1 ((measure_mono hsub2).trans_eq
          (by rw [renyiExtMeasure_prod_univ hN (measurableSet_singleton _), measure_singleton]))
      rw [measureReal_congr hae,
        renyiExtMeasure_Icc_prod_Iic_real hN
          ((strictMono_renyiBranch hN1 hi).monotone (zero_le_I x)) w]
    let S₁ : Set (I × I) := ⋃ k ∈ Finset.range (j - N), A (N + k) ×ˢ Set.Iic (1 : I)
    let S₂ : Set (I × I) := A j ×ˢ Set.Iic r
    have hpre_ae : renyiNatExt N ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =ᵐ[renyiExtMeasure N] S₁ ∪ S₂ := by
      rw [eventuallyEqSet_iff]
      filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with ⟨u, v⟩ ⟨hu1, _⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, fst_renyiNatExt,
        snd_renyiNatExt_of_ne_one N hu1, S₁, S₂, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
        A, Set.mem_ofPred_eq, le_one_I v, and_true]
      set i : ℕ := renyiNatDigit N 1 u
      have hi : N ≤ i := le_renyiNatDigit hN1 (Or.inl hu1)
      have hu_dig : renyiDigit₁ N u = (i : ℕ∞) := by
        rw [← renyiDigit_one_eq, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1)]
      constructor
      · rintro ⟨hux, huv⟩
        rcases lt_trichotomy i j with hij | hij | hij
        · exact Or.inl ⟨i - N, by omega, by rw [Nat.add_sub_of_le hi]; exact ⟨hu_dig, hux⟩⟩
        · right
          have hy_br' : renyiBranch N i r = y := hij ▸ hy_br
          have hij' : N ≤ i := hij ▸ hj
          rw [← hy_br', (strictMono_renyiBranch hN1 hij').le_iff_le] at huv
          exact ⟨⟨hij ▸ hu_dig, hux⟩, huv⟩
        · exfalso
          have hij1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
          have hdiv : (N : ℝ) / i ≤ (N : ℝ) / ((j : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hij1
          have h0v := Subtype.coe_le_coe.2
            ((strictMono_renyiBranch hN1 hi).monotone (zero_le_I v))
          rw [coe_renyiBranch hN1 hi, Set.Icc.coe_zero, zero_add] at h0v
          linarith [hy_bounds.2, show (renyiBranch N i v : ℝ) ≤ (y : ℝ) from huv]
      · rintro (⟨k, hkj, hk_dig, hux⟩ | ⟨⟨hj_dig, hux⟩, hvr⟩)
        · have hki : N + k = i := Nat.cast_inj.1 (hk_dig.symm.trans hu_dig)
          rw [← hki]
          refine ⟨hux, Subtype.coe_le_coe.1 ?_⟩
          have hkN : N ≤ N + k := Nat.le_add_right N k
          have hv1 := Subtype.coe_le_coe.2
            ((strictMono_renyiBranch hN1 hkN).monotone (le_one_I v))
          have h1_coe : (renyiBranch N (N + k) 1 : ℝ) = 1 - (N : ℝ) / (((N + k : ℕ) : ℝ) + 1) := by
            rw [coe_renyiBranch hN1 hkN 1, Set.Icc.coe_one, add_comm]
          have hv1' : (renyiBranch N (N + k) v : ℝ) ≤ 1 - (N : ℝ) / (((N + k : ℕ) : ℝ) + 1) :=
            hv1.trans_eq h1_coe
          have hkj1 : ((N + k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast (show N + k + 1 ≤ j by omega)
          have hdiv : (N : ℝ) / j ≤ (N : ℝ) / (((N + k : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hkj1
          linarith [hy_bounds.1]
        · have hji : j = i := Nat.cast_inj.1 (hj_dig.symm.trans hu_dig)
          rw [← hji]
          exact ⟨hux, hy_br ▸ (strictMono_renyiBranch hN1 hj).monotone hvr⟩
    have hdisj_12 : Disjoint S₁ S₂ := by
      simp only [S₁, S₂, Set.disjoint_iUnion_left, Finset.mem_range]
      exact fun k hk ↦ Set.disjoint_left.2 fun p hp1 hp2 ↦
        Set.disjoint_left.1 (hA_disj (by omega)) hp1.1 hp2.1
    have hdisj_rg : Set.PairwiseDisjoint (↑(Finset.range (j - N)))
        (fun k ↦ A (N + k) ×ˢ Set.Iic (1 : I)) := fun k₁ _ k₂ _ hne ↦
      Set.disjoint_left.2 fun p hp1 hp2 ↦ Set.disjoint_left.1 (hA_disj (by omega)) hp1.1 hp2.1
    rw [measureReal_congr hpre_ae,
      measureReal_union hdisj_12 ((hA_meas j).prod measurableSet_Iic)
        (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_biUnion_finset hdisj_rg (fun k _ ↦ (hA_meas _).prod measurableSet_Iic)
        (fun _ _ ↦ measure_ne_top _ _)]
    set c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ with hc_def
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    let g : ℕ → ℝ := fun k ↦
      Real.log (((x : ℝ) + ((N + k : ℕ) : ℝ) - 1) / (((N + k : ℕ) : ℝ) - 1))
    have hterm_rg : ∀ k ∈ Finset.range (j - N),
        (renyiExtMeasure N).real (A (N + k) ×ˢ Set.Iic (1 : I)) = c * (g k - g (k + 1)) := by
      intro k _
      set i : ℕ := N + k
      have hiN : N ≤ i := Nat.le_add_right N k
      have hi2 : (2 : ℝ) ≤ i := le_trans hN2 (by exact_mod_cast hiN)
      rw [hA_Icc i hiN 1, renyiExtMeasure_real_Iic_prod_Iic hN (renyiBranch N i x) 1,
        renyiExtMeasure_real_Iic_prod_Iic hN (renyiBranch N i 0) 1, ← hc_def, Set.Icc.coe_one,
        coe_renyiBranch hN1 hiN x, coe_renyiBranch hN1 hiN 0, Set.Icc.coe_zero, zero_add,
        sub_self, mul_zero, sub_zero, mul_zero, sub_zero, ← mul_sub]
      dsimp only [g]; rw [show N + (k + 1) = i + 1 by omega]
      exact congr_arg (c * ·) (log_branch_one_term N x.2.1 hi2 hN2)
    have hsum_rg : (∑ k ∈ Finset.range (j - N),
        (renyiExtMeasure N).real (A (N + k) ×ˢ Set.Iic (1 : I))) =
        c * (Real.log (((x : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) -
             Real.log (((x : ℝ) + (j : ℝ) - 1) / ((j : ℝ) - 1))) := by
      rw [Finset.sum_congr rfl hterm_rg, ← Finset.mul_sum, finset_sum_range_sub g (j - N)]
      dsimp only [g]; rw [Nat.add_zero, Nat.add_sub_of_le hj]
    have hj2 : (2 : ℝ) ≤ j := le_trans hN2 (by exact_mod_cast hj)
    have hterm_j : (renyiExtMeasure N).real S₂ =
        c * (Real.log (((x : ℝ) + (j : ℝ) - 1) / ((x : ℝ) + (j : ℝ) - 1 + (r : ℝ))) -
             Real.log (((j : ℝ) - 1) / ((j : ℝ) - 1 + (r : ℝ)))) := by
      dsimp only [S₂]
      rw [hA_Icc j hj r, renyiExtMeasure_real_Iic_prod_Iic hN (renyiBranch N j x) r,
        renyiExtMeasure_real_Iic_prod_Iic hN (renyiBranch N j 0) r, ← hc_def,
        coe_renyiBranch hN1 hj x, coe_renyiBranch hN1 hj 0, Set.Icc.coe_zero, zero_add, ← mul_sub]
      exact congr_arg (c * ·) (log_branch_tail_term N x.2.1 r.2.1 hj2 hN2)
    have hy_coe : (y : ℝ) = 1 - (N : ℝ) / ((r : ℝ) + j) := by
      rw [← hy_br, coe_renyiBranch hN1 hj r]
    rw [hsum_rg, hterm_j, renyiExtMeasure_real_Iic_prod_Iic hN x y, ← hc_def, ← mul_add,
      log_combine_branch_sum hN2 hj x.2.1 y.2.1 (coe_lt_one_of_ne_one hy1) r.2.1 hy_coe]
/-- Exact invariance of `renyiExtMeasure N` under `renyiNatExtInv N` for $2 \le N$. -/
theorem measurePreserving_renyiNatExtInv {N : ℕ} (hN : 2 ≤ N) :
    MeasurePreserving (renyiNatExtInv N) (renyiExtMeasure N) (renyiExtMeasure N) := by
  rw [renyiNatExtInv_eq_swap_comp]
  exact (measurePreserving_swap_renyiExtMeasure N).comp
    ((measurePreserving_renyiNatExt hN).comp (measurePreserving_swap_renyiExtMeasure N))
/-- Exact invariance of `renyiExtMeasure N` under all signed powers `renyiNatExtZPow N l` for
$2 \le N$ and $l \in \mathbb{Z}$. -/
theorem measurePreserving_renyiNatExtZPow {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    MeasurePreserving (renyiNatExtZPow N l) (renyiExtMeasure N) (renyiExtMeasure N) := by
  rw [renyiNatExtZPow_def]
  cases l with
  | ofNat m => exact (measurePreserving_renyiNatExt hN).iterate m
  | negSucc m => exact (measurePreserving_renyiNatExtInv hN).iterate (m + 1)

end Papers.arxiv_2309_12649
end
