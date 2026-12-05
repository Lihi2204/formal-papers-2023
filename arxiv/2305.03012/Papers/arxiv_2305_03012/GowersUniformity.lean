module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import PaperLib.Combinatorics.Hypergraph.Quasirandom

/-!
# Real Gowers Uniformity Norms, Uniform Additive Sets, Dual Functions, and Hypergraph Recalls

This module develops the real-valued Gowers uniformity norm toolkit and hypergraph quasirandomness
recalls for Davi Castro-Silva, *Quasirandom additive sets and Cayley hypergraphs*
(`arXiv:2305.03012v1`), proved entirely under standard Lean axioms:

1. **Real-valued Gowers uniformity norms**: `realGowersDiag`, `realGowersNorm`, their exact
   correspondence with complex `AddCommGroup.gowersNorm`, recursive multiplicative-derivative
   splitting `realGowersDiag_succ_eq_expect`, and the universal lower bound
   `realGowersNorm_ge_card_inv_rpow` for $\{-1, 1\}$-valued functions.
2. **Uniform additive sets, translation invariance, and dual functions**: `setDensity`,
   `setIndicator`, `balancedIndicator`, `IsUniformSet`, `translateOp`, `puncturedCube`, and
   `dualFun`.
3. **$\{0, 1\}$-linear forms and averaging**: `evalLinearForm` and `expect_sum_fin_eq_expect`.
4. **Hypergraph quasirandomness recalls**: `gowers_cauchy_schwarz`, `abs_gowers_cauchy_schwarz`,
   `cutNorm_pred_le_octNorm`, `towsner_equivalence`, and
   `abs_injHomCount_sub_homDensity_mul_pow_le`.

## Main declarations

* `Papers.arxiv_2305_03012.realGowersDiag`, `Papers.arxiv_2305_03012.realGowersNorm`,
  `Papers.arxiv_2305_03012.realGowersDiag_succ_eq_expect`,
  `Papers.arxiv_2305_03012.realGowersNorm_ge_card_inv_rpow`.
* `Papers.arxiv_2305_03012.setDensity`, `Papers.arxiv_2305_03012.setIndicator`,
  `Papers.arxiv_2305_03012.balancedIndicator`, `Papers.arxiv_2305_03012.IsUniformSet`,
  `Papers.arxiv_2305_03012.translateOp`, `Papers.arxiv_2305_03012.puncturedCube`,
  `Papers.arxiv_2305_03012.dualFun`.
* `Papers.arxiv_2305_03012.evalLinearForm`,
  `Papers.arxiv_2305_03012.expect_sum_fin_eq_expect`.
* `Papers.arxiv_2305_03012.gowers_cauchy_schwarz`,
  `Papers.arxiv_2305_03012.abs_gowers_cauchy_schwarz`,
  `Papers.arxiv_2305_03012.cutNorm_pred_le_octNorm`,
  `Papers.arxiv_2305_03012.towsner_equivalence`,
  `Papers.arxiv_2305_03012.abs_injHomCount_sub_homDensity_mul_pow_le`.

## Source correspondence

* `intro.tex` (`arXiv:2305.03012v1`, Section 1):
  `realGowersNorm`, `IsUniformSet`, `realGowersNorm_two_pow_four_eq_sum_charFourierCoeff`,
  `realGowersNorm_mono`.
* `prelim.tex` (`arXiv:2305.03012v1`):
  * `\label{GowersCS}`: `gowers_cauchy_schwarz`, `abs_gowers_cauchy_schwarz`.
  * `\label{lem:cut<oct}`: `cutNorm_pred_le_octNorm`.
  * `\label{Towsnerthm}`: `towsner_equivalence`.
  * Section 2.2 (counting subhypergraphs): `abs_injHomCount_sub_homDensity_mul_pow_le`.
  * Section 2.3 (`\label{sec:examples}`, line 256): `realGowersDiag_succ_eq_expect`,
    `realGowersNorm_ge_card_inv_rpow`.
* `unif_qsr.tex` (`arXiv:2305.03012v1`):
  `translateOp`, `realGowersNorm_translateOp`, `puncturedCube`, `dualFun`, `evalLinearForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup
open scoped BigOperators

/-! ### Real-Valued Gowers Uniformity Norms -/

section RealGowersNorm

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized $2^k$-th power of the Gowers uniformity norm of $f : G \to \mathbb{R}$,
$\mathbb{E}_{x \in G}\,\mathbb{E}_{h \in G^k} \prod_{\omega \in \{0, 1\}^k}
f(x + \omega \cdot h)$. -/
noncomputable def realGowersDiag (k : ℕ) (f : G → ℝ) : ℝ :=
  𝔼 x : G, 𝔼 h : Fin k → G, ∏ ω : Fin k → Bool, f (x + cubeShift ω h)

/-- Definitional unfolding of `realGowersDiag`. -/
lemma realGowersDiag_def (k : ℕ) (f : G → ℝ) :
    realGowersDiag k f =
      𝔼 x : G, 𝔼 h : Fin k → G, ∏ ω : Fin k → Bool, f (x + cubeShift ω h) := by rfl

/-- Real-valued Gowers uniformity functional $\|f\|_{U^k} = (\Lambda_{\square^k}(f))^{1/2^k}$. -/
noncomputable def realGowersNorm (k : ℕ) (f : G → ℝ) : ℝ :=
  (realGowersDiag k f) ^ ((1 : ℝ) / (2 ^ k : ℝ))

/-- Definitional unfolding of `realGowersNorm`. -/
lemma realGowersNorm_def (k : ℕ) (f : G → ℝ) :
    realGowersNorm k f = (realGowersDiag k f) ^ ((1 : ℝ) / (2 ^ k : ℝ)) := by rfl

private lemma parityConj_ofReal (n : ℕ) (r : ℝ) : parityConj n (r : ℂ) = (r : ℂ) := by
  rw [parityConj_def]; split_ifs <;> simp

/-- Coercing `realGowersDiag` to $\mathbb{C}$ recovers `AddCommGroup.gowersBoxDiag`. -/
theorem ofReal_realGowersDiag (k : ℕ) (f : G → ℝ) :
    (realGowersDiag k f : ℂ) = gowersBoxDiag k (fun x ↦ (f x : ℂ)) := by
  rw [realGowersDiag_def, gowersBoxDiag_def, gowersBoxInner_def, Complex.ofReal_expect]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [Complex.ofReal_expect]
  refine expect_congr rfl fun h _ ↦ ?_
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun ω _ ↦ (parityConj_ofReal (cubeWeight ω) _).symm

/-- `realGowersDiag` equals the real part of `AddCommGroup.gowersBoxDiag` on the complexified
function. -/
theorem realGowersDiag_eq_gowersBoxDiag_re (k : ℕ) (f : G → ℝ) :
    realGowersDiag k f = (gowersBoxDiag k (fun x ↦ (f x : ℂ))).re := by
  rw [← ofReal_realGowersDiag, Complex.ofReal_re]

/-- `realGowersNorm` coincides with `AddCommGroup.gowersNorm` on
$x \mapsto (f(x) : \mathbb{C})$. -/
theorem realGowersNorm_eq_gowersNorm (k : ℕ) (f : G → ℝ) :
    realGowersNorm k f = gowersNorm k (fun x ↦ (f x : ℂ)) := by
  rw [realGowersNorm_def, gowersNorm_def, realGowersDiag_eq_gowersBoxDiag_re]

/-- Nonnegativity of `realGowersDiag` for $k \ge 1$. -/
theorem realGowersDiag_nonneg {k : ℕ} (hk : 1 ≤ k) (f : G → ℝ) : 0 ≤ realGowersDiag k f := by
  rw [realGowersDiag_eq_gowersBoxDiag_re]
  exact gowersBoxDiag_re_nonneg hk _

/-- Nonnegativity of `realGowersNorm` for $k \ge 1$. -/
theorem realGowersNorm_nonneg {k : ℕ} (hk : 1 ≤ k) (f : G → ℝ) : 0 ≤ realGowersNorm k f := by
  rw [realGowersNorm_eq_gowersNorm]
  exact gowersNorm_nonneg hk _

/-- Raising `realGowersNorm k f` to the $2^k$-th power recovers `realGowersDiag k f` for
$k \ge 1$. -/
theorem realGowersNorm_pow_two_pow {k : ℕ} (hk : 1 ≤ k) (f : G → ℝ) :
    realGowersNorm k f ^ (2 ^ k) = realGowersDiag k f := by
  rw [realGowersNorm_eq_gowersNorm, realGowersDiag_eq_gowersBoxDiag_re]
  exact gowersNorm_pow_two_pow hk _

/-- The zero function has $U^k$ norm zero for $k \ge 1$. -/
@[simp, grind =]
theorem realGowersNorm_zero {k : ℕ} (hk : 1 ≤ k) : realGowersNorm k (0 : G → ℝ) = 0 := by
  rw [realGowersNorm_eq_gowersNorm]
  exact gowersNorm_zero hk

/-- Monotonicity of Gowers uniformity norms: $\|f\|_{U^d} \le \|f\|_{U^k}$ for $1 \le d \le k$. -/
theorem realGowersNorm_mono {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (f : G → ℝ) :
    realGowersNorm d f ≤ realGowersNorm k f := by
  rw [realGowersNorm_eq_gowersNorm, realGowersNorm_eq_gowersNorm]
  exact gowersNorm_mono hd hdk _

/-- Triangle inequality $\|f + g\|_{U^k} \le \|f\|_{U^k} + \|g\|_{U^k}$ for $k \ge 1$. -/
theorem realGowersNorm_add_le {k : ℕ} (hk : 1 ≤ k) (f g : G → ℝ) :
    realGowersNorm k (f + g) ≤ realGowersNorm k f + realGowersNorm k g := by
  rw [realGowersNorm_eq_gowersNorm, realGowersNorm_eq_gowersNorm, realGowersNorm_eq_gowersNorm]
  have hcast : (fun x : G ↦ ((f + g) x : ℂ)) = (fun x ↦ (f x : ℂ)) + (fun x ↦ (g x : ℂ)) := by
    ext x; simp
  rw [hcast]
  exact gowersNorm_add_le hk _ _

/-- Real scalar homogeneity $\|c \cdot f\|_{U^k} = |c|\,\|f\|_{U^k}$ for $k \ge 1$. -/
theorem realGowersNorm_smul {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (f : G → ℝ) :
    realGowersNorm k (c • f) = |c| * realGowersNorm k f := by
  rw [realGowersNorm_eq_gowersNorm, realGowersNorm_eq_gowersNorm]
  have hcast : (fun x : G ↦ ((c • f) x : ℂ)) = (c : ℂ) • (fun x ↦ (f x : ℂ)) := by
    ext x; simp
  rw [hcast, gowersNorm_smul hk (c : ℂ), Complex.norm_real, Real.norm_eq_abs]

/-- Negation invariance $\|-f\|_{U^k} = \|f\|_{U^k}$ for $k \ge 1$. -/
@[simp, grind =]
theorem realGowersNorm_neg {k : ℕ} (hk : 1 ≤ k) (f : G → ℝ) :
    realGowersNorm k (-f) = realGowersNorm k f := by
  have hneg : (-f : G → ℝ) = (-1 : ℝ) • f := by ext x; simp
  rw [hneg, realGowersNorm_smul hk, abs_neg, abs_one, one_mul]

/-- Faithfulness of the $U^k$ norm for $k \ge 2$: $\|f\|_{U^k} = 0 \iff f = 0$. -/
@[simp, grind =]
theorem realGowersNorm_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) {f : G → ℝ} :
    realGowersNorm k f = 0 ↔ f = 0 := by
  rw [realGowersNorm_eq_gowersNorm, gowersNorm_eq_zero_iff hk]
  exact ⟨fun h ↦ funext fun x ↦ Complex.ofReal_eq_zero.mp (congr_fun h x),
    fun h ↦ funext fun x ↦ by simp [h]⟩

/-- Functions bounded in absolute value by $1$ have $U^k$ norm at most $1$ for $k \ge 1$. -/
theorem realGowersNorm_le_one_of_abs_le_one {k : ℕ} (hk : 1 ≤ k) {f : G → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : realGowersNorm k f ≤ 1 := by
  rw [realGowersNorm_eq_gowersNorm]
  exact gowersNorm_le_one_of_norm_le_one hk fun x ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hf x

/-- At degree $k = 1$, $\|f\|_{U^1} = |\mathbb{E}_{x \in G}\,f(x)|$. -/
theorem realGowersNorm_one_eq_abs_expect (f : G → ℝ) :
    realGowersNorm 1 f = |𝔼 x : G, f x| := by
  rw [realGowersNorm_eq_gowersNorm, gowersNorm_one_eq_norm_expect, ← Complex.ofReal_expect,
    Complex.norm_real, Real.norm_eq_abs]

/-- Exact $U^2$ fourth-moment identity
$\|f\|_{U^2}^4 = \sum_{\gamma \in \widehat{G}} |\widehat{f}(\gamma)|^4$. -/
theorem realGowersNorm_two_pow_four_eq_sum_charFourierCoeff (f : G → ℝ) :
    realGowersNorm 2 f ^ 4 =
      ∑ χ : AddChar G ℂ, ‖AddChar.charFourierCoeff (fun x ↦ (f x : ℂ)) χ‖ ^ 4 := by
  rw [realGowersNorm_eq_gowersNorm, AddChar.gowersNorm_two_pow_four_eq_sum_charFourierCoeff]

private def finSnocEquiv (k : ℕ) (α : Type*) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by rcases p with ⟨u, a⟩; exact Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f

/-- Inductive splitting of the real Gowers uniformity diagonal into an average of multiplicative
derivatives: $\Lambda_{\square^{k+1}}(f) =
  \mathbb{E}_{h \in G}\,\Lambda_{\square^k}(\Delta_h f)$. -/
theorem realGowersDiag_succ_eq_expect (k : ℕ) (f : G → ℝ) :
    realGowersDiag (k + 1) f = 𝔼 h : G, realGowersDiag k (fun x ↦ f x * f (x + h)) := by
  rw [realGowersDiag_def]
  have hinner (x : G) :
      (𝔼 h : Fin (k + 1) → G, ∏ ω : Fin (k + 1) → Bool, f (x + cubeShift ω h)) =
        𝔼 a : G, 𝔼 h' : Fin k → G,
          ∏ ω : Fin k → Bool, (f (x + cubeShift ω h') * f (x + cubeShift ω h' + a)) := by
    rw [← Fintype.expect_equiv (finSnocEquiv k G)
      (fun p ↦ ∏ ω : Fin (k + 1) → Bool, f (x + cubeShift ω (Fin.snoc p.1 p.2)))
      (fun h ↦ ∏ ω : Fin (k + 1) → Bool, f (x + cubeShift ω h)) (fun _ ↦ rfl),
      ← univ_product_univ, expect_product, expect_comm]
    refine expect_congr rfl fun a _ ↦ expect_congr rfl fun h' _ ↦ ?_
    rw [← Fintype.prod_equiv (finSnocEquiv k Bool)
      (fun q ↦ f (x + cubeShift (Fin.snoc q.1 q.2) (Fin.snoc h' a)))
      (fun ω ↦ f (x + cubeShift ω (Fin.snoc h' a))) (fun _ ↦ rfl),
      Fintype.prod_prod_type]
    refine prod_congr rfl fun ω _ ↦ ?_
    rw [Fintype.prod_bool, mul_comm, cubeShift_snoc_false, cubeShift_snoc_true,
      Fin.init_snoc, Fin.snoc_last, add_assoc]
  simp_rw [hinner]
  rw [expect_comm]
  refine expect_congr rfl fun a _ ↦ ?_
  rw [realGowersDiag_def]

end RealGowersNorm

/-- Universal lower bound $\|f\|_{U^k} \ge |G|^{-1/2^k}$ for every $\{-1, 1\}$-valued function $f$
on a finite additive abelian group $G$ and every $k \ge 2$. -/
theorem realGowersNorm_ge_card_inv_rpow {k : ℕ} (hk : 2 ≤ k) {G : Type*} [AddCommGroup G]
    [Fintype G] {f : G → ℝ} (hf : ∀ x, |f x| = 1) :
    (Fintype.card G : ℝ) ^ (-((1 : ℝ) / (2 ^ k : ℝ))) ≤ realGowersNorm k f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 1 ≤ m := by omega
  let g : G → ℝ := fun h ↦ realGowersDiag m (fun x ↦ f x * f (x + h))
  have hg0 : g 0 = 1 := by
    have hfun : (fun x : G ↦ f x * f (x + 0)) = fun _ ↦ (1 : ℝ) := by
      ext x
      rw [add_zero, ← sq, ← sq_abs, hf x, one_pow]
    change realGowersDiag m (fun x ↦ f x * f (x + 0)) = 1
    rw [hfun, realGowersDiag_def]
    simp
  have hdiag : (Fintype.card G : ℝ)⁻¹ ≤ realGowersDiag (m + 1) f := by
    rw [realGowersDiag_succ_eq_expect, Fintype.expect_eq_sum_div_card, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc (1 : ℝ) = g 0 := hg0.symm
      _ ≤ ∑ h : G, g h :=
        single_le_sum (f := g) (fun h _ ↦ realGowersDiag_nonneg hm _) (mem_univ (0 : G))
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.inv_rpow (Nat.cast_nonneg _), realGowersNorm_def]
  exact Real.rpow_le_rpow (inv_nonneg.mpr (Nat.cast_nonneg _)) hdiag (by positivity)

/-! ### Set Uniformity, Translation Invariance, and Gowers Dual Functions -/

section SetUniformityAndTranslation

/-- Density $|A| / |G|$ of a subset $A \subseteq G$ of a finite ambient type $G$. -/
noncomputable def setDensity {G : Type*} [Fintype G] (A : Set G) : ℝ :=
  (Nat.card A : ℝ) / (Fintype.card G : ℝ)

/-- Definitional unfolding of `setDensity`. -/
lemma setDensity_def {G : Type*} [Fintype G] (A : Set G) :
    setDensity A = (Nat.card A : ℝ) / (Fintype.card G : ℝ) := by rfl

/-- $\{0, 1\}$-valued indicator $\mathbf{1}_A : G \to \mathbb{R}$ of a subset $A \subseteq G$. -/
noncomputable def setIndicator {G : Type*} (A : Set G) : G → ℝ := by
  classical exact fun x ↦ if x ∈ A then 1 else 0

/-- Definitional characterization of `setIndicator` under decidable membership. -/
lemma setIndicator_def {G : Type*} (A : Set G) [DecidablePred (· ∈ A)] (x : G) :
    setIndicator A x = if x ∈ A then 1 else 0 := by
  classical simp only [setIndicator]; split_ifs <;> rfl

/-- Evaluation of `setIndicator` on an element of $A$. -/
@[simp, grind =]
lemma setIndicator_of_mem {G : Type*} {A : Set G} {x : G} (hx : x ∈ A) :
    setIndicator A x = 1 := by
  classical simp [setIndicator, hx]

/-- Evaluation of `setIndicator` outside $A$. -/
@[simp, grind =]
lemma setIndicator_of_notMem {G : Type*} {A : Set G} {x : G} (hx : x ∉ A) :
    setIndicator A x = 0 := by
  classical simp [setIndicator, hx]

/-- Nonnegativity of `setIndicator`. -/
lemma setIndicator_nonneg {G : Type*} (A : Set G) (x : G) : 0 ≤ setIndicator A x := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Upper bound `setIndicator A x ≤ 1`. -/
lemma setIndicator_le_one {G : Type*} (A : Set G) (x : G) : setIndicator A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Balanced indicator function $f_A(x) = \mathbf{1}_A(x) - \delta(A)$ of $A \subseteq G$. -/
noncomputable def balancedIndicator {G : Type*} [Fintype G] (A : Set G) : G → ℝ :=
  fun x ↦ setIndicator A x - setDensity A

/-- Definitional unfolding of `balancedIndicator`. -/
lemma balancedIndicator_def {G : Type*} [Fintype G] (A : Set G) :
    balancedIndicator A = fun x ↦ setIndicator A x - setDensity A := by rfl

/-- Pointwise evaluation of `balancedIndicator`. -/
@[simp, grind =]
lemma balancedIndicator_apply {G : Type*} [Fintype G] (A : Set G) (x : G) :
    balancedIndicator A x = setIndicator A x - setDensity A := by rfl

/-- The density of a subset $A \subseteq G$ equals the expectation of its indicator function. -/
theorem setDensity_eq_expect_setIndicator {G : Type*} [Fintype G] (A : Set G) :
    setDensity A = 𝔼 x : G, setIndicator A x := by
  classical
  rw [setDensity_def, Fintype.expect_eq_sum_div_card]
  congr 1
  have hsum : (∑ x : G, setIndicator A x) = (#(univ.filter (· ∈ A)) : ℝ) := by
    simp_rw [setIndicator_def]
    simp
  rw [hsum, Nat.card_eq_fintype_card, Fintype.card_ofFinset (univ.filter (· ∈ A)) (by simp)]

/-- Nonnegativity $0 \le \delta(A)$ of set density. -/
theorem setDensity_nonneg {G : Type*} [Fintype G] (A : Set G) : 0 ≤ setDensity A := by
  rw [setDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound $\delta(A) \le 1$ on set density in a nonempty finite ambient type. -/
theorem setDensity_le_one {G : Type*} [Fintype G] [Nonempty G] (A : Set G) : setDensity A ≤ 1 := by
  rw [setDensity_eq_expect_setIndicator]
  exact expect_le univ_nonempty fun x _ ↦ setIndicator_le_one A x

/-- Pointwise $1$-boundedness $|f_A(x)| \le 1$ of the balanced indicator on a nonempty finite
type. -/
theorem abs_balancedIndicator_le_one {G : Type*} [Fintype G] [Nonempty G] (A : Set G) (x : G) :
    |balancedIndicator A x| ≤ 1 := by
  rw [balancedIndicator_apply, abs_le]
  have hd0 := setDensity_nonneg A
  have hd1 := setDensity_le_one A
  have hi0 := setIndicator_nonneg A x
  have hi1 := setIndicator_le_one A x
  constructor <;> linarith

/-- Zero-mean identity $\mathbb{E}_{x \in G}\,f_A(x) = 0$ for the balanced indicator. -/
@[grind =]
theorem expect_balancedIndicator_eq_zero {G : Type*} [Fintype G] [Nonempty G] (A : Set G) :
    (𝔼 x : G, balancedIndicator A x) = 0 := by
  simp_rw [balancedIndicator_apply]
  rw [expect_sub_distrib, ← setDensity_eq_expect_setIndicator, Fintype.expect_const, sub_self]

/-- A subset $A \subseteq G$ of a finite additive abelian group is $\varepsilon$-uniform of degree
$d$ if $\|f_A\|_{U^{d+1}} \le \varepsilon$. -/
def IsUniformSet (d : ℕ) (ε : ℝ) {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) : Prop :=
  realGowersNorm (d + 1) (balancedIndicator A) ≤ ε

/-- Definitional unfolding of `IsUniformSet`. -/
lemma isUniformSet_def (d : ℕ) (ε : ℝ) {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    IsUniformSet d ε A = (realGowersNorm (d + 1) (balancedIndicator A) ≤ ε) := by rfl

/-- Characterization of `IsUniformSet` via `realGowersNorm`. -/
@[simp, grind =]
lemma isUniformSet_iff {d : ℕ} {ε : ℝ} {G : Type*} [AddCommGroup G] [Fintype G] {A : Set G} :
    IsUniformSet d ε A ↔ realGowersNorm (d + 1) (balancedIndicator A) ≤ ε := by exact Iff.rfl

/-- Degree monotonicity of set uniformity: if $A$ is $\varepsilon$-uniform of degree $d_2$, then $A$
is $\varepsilon$-uniform of every lower degree $d_1 \le d_2$. -/
theorem IsUniformSet.anti_deg {d₁ d₂ : ℕ} {ε : ℝ} {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Set G} (hd : d₁ ≤ d₂) (hA : IsUniformSet d₂ ε A) : IsUniformSet d₁ ε A := by
  rw [isUniformSet_iff] at hA ⊢
  exact (realGowersNorm_mono (Nat.le_add_left 1 d₁) (Nat.add_le_add_right hd 1) _).trans hA

/-- Translation operator $(\mathrm{T}^a f)(x) = f(x + a)$ on real-valued functions on $G$. -/
def translateOp {G : Type*} [Add G] (a : G) (f : G → ℝ) : G → ℝ := fun x ↦ f (x + a)

/-- Definitional unfolding of `translateOp`. -/
lemma translateOp_def {G : Type*} [Add G] (a : G) (f : G → ℝ) :
    translateOp a f = fun x ↦ f (x + a) := by rfl

/-- Pointwise evaluation of `translateOp`. -/
@[simp, grind =]
lemma translateOp_apply {G : Type*} [Add G] (a : G) (f : G → ℝ) (x : G) :
    translateOp a f x = f (x + a) := by rfl

/-- Translation by $0$ acts as the identity. -/
@[simp, grind =]
lemma translateOp_zero {G : Type*} [AddZeroClass G] (f : G → ℝ) : translateOp 0 f = f := by
  ext x; simp

/-- Translating `setIndicator A` by $a \in G$ yields the indicator of
$A - a = \{y - a \mid y \in A\}$. -/
theorem translateOp_setIndicator {G : Type*} [AddGroup G] (a : G) (A : Set G) :
    translateOp a (setIndicator A) = setIndicator ((fun y ↦ y - a) '' A) := by
  ext x
  have hmem : x ∈ (fun y ↦ y - a) '' A ↔ x + a ∈ A :=
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h ↦ ⟨x + a, h, add_sub_cancel_right x a⟩⟩
  by_cases hx : x + a ∈ A
  · rw [translateOp_apply, setIndicator_of_mem hx, setIndicator_of_mem (hmem.mpr hx)]
  · rw [translateOp_apply, setIndicator_of_notMem hx, setIndicator_of_notMem (hmem.not.mpr hx)]

/-- Translation invariance of `realGowersDiag`. -/
@[simp, grind =]
theorem realGowersDiag_translateOp {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (a : G) (f : G → ℝ) :
    realGowersDiag k (translateOp a f) = realGowersDiag k f := by
  rw [realGowersDiag_def, realGowersDiag_def]
  refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x ↦
    expect_congr rfl fun h _ ↦ prod_congr rfl fun ω _ ↦ ?_
  simpa only [translateOp_apply, Equiv.coe_addRight] using
    congr_arg f (show x + cubeShift ω h + a = x + a + cubeShift ω h by abel)

/-- Translation invariance $\|\mathrm{T}^a f\|_{U^k} = \|f\|_{U^k}$ of `realGowersNorm`. -/
@[simp, grind =]
theorem realGowersNorm_translateOp {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (a : G) (f : G → ℝ) :
    realGowersNorm k (translateOp a f) = realGowersNorm k f := by
  rw [realGowersNorm_def, realGowersNorm_def, realGowersDiag_translateOp]

/-- Punctured discrete hypercube $\{0, 1\}^m \setminus \{0\}$. -/
def puncturedCube (m : ℕ) : Finset (Fin m → Bool) :=
  univ.erase (fun _ ↦ false)

/-- Definitional unfolding of `puncturedCube`. -/
lemma puncturedCube_def (m : ℕ) :
    puncturedCube m = univ.erase (fun _ ↦ false) := by rfl

/-- Membership in `puncturedCube m` means $\omega$ is not identically `false`. -/
@[simp, grind =]
lemma mem_puncturedCube {m : ℕ} {ω : Fin m → Bool} :
    ω ∈ puncturedCube m ↔ ω ≠ fun _ ↦ false := by
  simp [puncturedCube]

/-- Cardinality $|\{0, 1\}^m \setminus \{0\}| = 2^m - 1$. -/
@[simp, grind =]
lemma card_puncturedCube (m : ℕ) : #(puncturedCube m) = 2 ^ m - 1 := by
  simp [puncturedCube]

/-- For $m \ge 1$, the punctured hypercube $\{0, 1\}^m \setminus \{0\}$ is nonempty. -/
lemma puncturedCube_nonempty {m : ℕ} (hm : 1 ≤ m) : (puncturedCube m).Nonempty := by
  refine ⟨fun _ ↦ true, mem_puncturedCube.mpr fun h ↦ ?_⟩
  have h0 := congr_fun h ⟨0, hm⟩
  simp at h0

/-- Every vertex $\omega \in \{0, 1\}^m \setminus \{0\}$ has at least one `true` coordinate. -/
lemma exists_true_of_mem_puncturedCube {m : ℕ} {ω : Fin m → Bool}
    (hω : ω ∈ puncturedCube m) : ∃ i : Fin m, ω i = true := by
  by_contra hall
  push Not at hall
  exact (mem_puncturedCube.mp hω) (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))

/-- Every vertex $\omega \in \{0, 1\}^m \setminus \{0\}$ has positive Hamming weight
$|\omega|_1 \ge 1$. -/
lemma one_le_cubeWeight_of_mem_puncturedCube {m : ℕ} {ω : Fin m → Bool}
    (hω : ω ∈ puncturedCube m) : 1 ≤ cubeWeight ω := by
  obtain ⟨i, hi⟩ := exists_true_of_mem_puncturedCube hω
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

/-- Gowers $U^m$-dual function
$(\mathcal{D}_m f)(y) = \mathbb{E}_{h \in G^m} \prod_{\omega \in \{0, 1\}^m \setminus \{0\}}
f(y + \omega \cdot h)$. -/
noncomputable def dualFun (m : ℕ) {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (y : G) : ℝ :=
  𝔼 h : Fin m → G, ∏ ω ∈ puncturedCube m, f (y + cubeShift ω h)

/-- Definitional unfolding of `dualFun`. -/
lemma dualFun_def (m : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    dualFun m f = fun y ↦ 𝔼 h : Fin m → G, ∏ ω ∈ puncturedCube m, f (y + cubeShift ω h) := by rfl

/-- Pointwise evaluation of `dualFun`. -/
@[simp, grind =]
lemma dualFun_apply (m : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (y : G) :
    dualFun m f y = 𝔼 h : Fin m → G, ∏ ω ∈ puncturedCube m, f (y + cubeShift ω h) := by rfl

/-- Factorization $\Lambda_{\square^m}(f) = \mathbb{E}_{y \in G}\,[f(y)\,(\mathcal{D}_m f)(y)]$. -/
theorem realGowersDiag_eq_expect_mul_dualFun (m : ℕ) {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) :
    realGowersDiag m f = 𝔼 y : G, f y * dualFun m f y := by
  rw [realGowersDiag_def]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [dualFun_apply, mul_expect]
  refine expect_congr rfl fun h _ ↦ ?_
  have hsplit := mul_prod_erase univ (fun ω : Fin m → Bool ↦ f (y + cubeShift ω h))
    (mem_univ (fun _ ↦ false))
  rw [← hsplit, cubeShift_const_false, add_zero, puncturedCube_def]

/-- Dual-function identity
$\|f\|_{U^m}^{2^m} = \mathbb{E}_{y \in G}\,[f(y)\,(\mathcal{D}_m f)(y)]$ for $m \ge 1$. -/
theorem realGowersNorm_pow_eq_expect_mul_dualFun {m : ℕ} (hm : 1 ≤ m)
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    realGowersNorm m f ^ (2 ^ m) = 𝔼 y : G, f y * dualFun m f y :=
  (realGowersNorm_pow_two_pow hm f).trans (realGowersDiag_eq_expect_mul_dualFun m f)

/-- Pointwise $1$-boundedness $|(\mathcal{D}_m f)(y)| \le 1$ whenever $|f| \le 1$ everywhere. -/
theorem abs_dualFun_le_one (m : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (y : G) : |dualFun m f y| ≤ 1 := by
  rw [dualFun_apply]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun h _ ↦ ?_)
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hf _)

end SetUniformityAndTranslation

/-! ### $\{0, 1\}$-Linear Forms and Averaging -/

section LinearForms

/-- Evaluation $\phi(x) = \sum_{v \in \phi} x_v$ of a $\{0, 1\}$-linear form $\phi \subseteq V$
on $x \in G^V$. -/
def evalLinearForm {V G : Type*} [AddCommMonoid G] (φ : Finset V) (x : V → G) : G :=
  ∑ v ∈ φ, x v

/-- Definitional unfolding of `evalLinearForm`. -/
lemma evalLinearForm_def {V G : Type*} [AddCommMonoid G] (φ : Finset V) (x : V → G) :
    evalLinearForm φ x = ∑ v ∈ φ, x v := by rfl

/-- The empty $\{0, 1\}$-linear form evaluates to $0$. -/
@[simp, grind =]
lemma evalLinearForm_empty {V G : Type*} [AddCommMonoid G] (x : V → G) :
    evalLinearForm ∅ x = 0 := by simp [evalLinearForm]

/-- A singleton $\{0, 1\}$-linear form $\{v\}$ evaluates to the coordinate $x_v$. -/
@[simp, grind =]
lemma evalLinearForm_singleton {V G : Type*} [AddCommMonoid G] (v : V) (x : V → G) :
    evalLinearForm {v} x = x v := by simp [evalLinearForm]

/-- Averaging $F(\sum_{i \in \mathrm{Fin}\,r} z_i)$ over $z \in G^r$ equals
$\mathbb{E}_{x \in G} F(x)$ whenever $r \ge 1$. -/
theorem expect_sum_fin_eq_expect {r : ℕ} (hr : 1 ≤ r) {G : Type*}
    [AddCommGroup G] [Fintype G] (F : G → ℝ) :
    (𝔼 z : Fin r → G, F (∑ i : Fin r, z i)) = 𝔼 x : G, F x := by
  let i₀ : Fin r := ⟨0, hr⟩
  let e := Equiv.piSplitAt i₀ (fun _ : Fin r ↦ G)
  rw [← Fintype.expect_equiv e.symm
    (fun p : G × ({j : Fin r // j ≠ i₀} → G) ↦ F (∑ i : Fin r, e.symm p i))
    (fun z : Fin r → G ↦ F (∑ i : Fin r, z i)) (fun _ ↦ rfl),
    ← univ_product_univ, expect_product, expect_comm]
  refine (expect_congr rfl fun y _ ↦ ?_).trans (Fintype.expect_const _)
  have hsum (a : G) :
      (∑ i : Fin r, e.symm (a, y) i) = a + ∑ j : {j : Fin r // j ≠ i₀}, y j := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ ↦ ?_)
    · simp [e]
    · simp [e, j.2]
  simp_rw [hsum]
  exact Fintype.expect_equiv (Equiv.addRight (∑ j : {j : Fin r // j ≠ i₀}, y j))
    (fun a ↦ F (a + ∑ j, y j)) F fun _ ↦ rfl

end LinearForms

/-! ### Preliminary Hypergraph Quasirandomness Recalls -/

section HypergraphRecalls

/-- Gowers–Cauchy–Schwarz inequality for the octahedral generalized inner product. -/
theorem gowers_cauchy_schwarz {k : ℕ} {V : Type*} [Fintype V] (hk : 1 ≤ k)
    (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    Hypergraph.octInner f ≤ ∏ ω : Fin k → Bool, Hypergraph.octNorm (f ω) :=
  Hypergraph.octInner_le_prod_octNorm hk f

/-- Modulus form of the Gowers–Cauchy–Schwarz inequality for the octahedral inner product. -/
theorem abs_gowers_cauchy_schwarz {k : ℕ} {V : Type*} [Fintype V] (hk : 1 ≤ k)
    (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    |Hypergraph.octInner f| ≤ ∏ ω : Fin k → Bool, Hypergraph.octNorm (f ω) :=
  Hypergraph.abs_octInner_le_prod_octNorm hk f

/-- Domination of the `(k - 1)`-cut norm by the `k`-octahedral norm for `2 ≤ k`. -/
theorem cutNorm_pred_le_octNorm {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    (f : (Fin k → V) → ℝ) :
    Hypergraph.cutNorm (k - 1) f ≤ Hypergraph.octNorm f :=
  Hypergraph.cutNorm_pred_le_octNorm hk f

/-- Towsner's quantitative equivalence theorem for order-`d` quasirandomness of `k`-uniform
hypergraphs (`d < k`). -/
theorem towsner_equivalence {k d : ℕ} (hdk : d < k) :
    Hypergraph.SymUniform.ArePairwisePolynomiallyEquivalent
      (Hypergraph.SymUniform.towsnerProp k d) :=
  Hypergraph.SymUniform.towsner_equivalence hdk

/-- Comparing injective homomorphism counts `F.injHomCount G` with
`G.toSymUniform.homDensity F * |V| ^ |U|` incurs at most the diagonal collision error
`(|U|.choose 2) * |V| ^ (|U| - 1)`. -/
theorem abs_injHomCount_sub_homDensity_mul_pow_le {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] [Nonempty V] (hU : 1 ≤ Fintype.card U)
    (F : TauCeti.UniformHypergraph k U) (G : TauCeti.UniformHypergraph k V) :
    |(F.injHomCount G : ℝ) -
        G.toSymUniform.homDensity F * (Fintype.card V : ℝ) ^ Fintype.card U| ≤
      ((Fintype.card U).choose 2 : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card U - 1) :=
  Hypergraph.abs_injHomCount_sub_homDensity_mul_pow_le hU F G

end HypergraphRecalls

end Papers.arxiv_2305_03012
