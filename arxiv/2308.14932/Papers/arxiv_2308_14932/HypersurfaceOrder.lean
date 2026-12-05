module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Wiebe Colon Order Bounds, Linear-Form Obstructions, and Fermat-Node Telescoping

This module develops, under standard Lean axioms on canonical multivariate formal power series
carriers `MvPowerSeries (Fin 2) k` and their local hypersurface quotients, the three algebraic
engines underlying the generalized Loewy length calculations in Section 3 of Richard F. Bartels,
*Generalized Loewy length of Cohen-Macaulay local and graded rings* (`arXiv:2308.14932v3`):

1. **Wiebe's $2 \times 2$ Jacobian colon formula and bivariate order bound**:
   `colon_pair_eq_of_isWeaklyRegular` computes $((f, \zeta) : (x, y)) = (f, \zeta, f_1 \zeta_2 -
   f_2 \zeta_1)$ for weakly regular pairs `[x, y]` and `[f, ζ]` over any commutative ring,
   `not_colon_le_self` proves that $(J : \mathfrak{n}) \not\subseteq J$ whenever
   $\mathfrak{n}^g \subseteq J \subseteq \mathfrak{n} \ne \top$, and
   `order_add_le_succ_of_maximalIdeal_pow_le_span_pair` (together with its quotient form
   `quotient_order_add_le_succ_of_maximalIdeal_pow_le_span_singleton`) deduces $e + r \le g + 1$
   whenever $\mathfrak{n}^g \subseteq (f, \zeta)$ in $k\llbracket x, y \rrbracket$ with
   $f \in \mathfrak{n}^e$ and $\zeta \in \mathfrak{n}^r$.
2. **Discrete-valuation / Nakayama obstruction without linear nonzerodivisors**:
   `not_maximalIdeal_pow_le_span_pair_of_forall_linear_not_isSMulRegular` and
   `not_maximalIdeal_pow_quotient_le_span_singleton_of_forall_linear_not_isSMulRegular` show that
   if $R = k\llbracket x, y \rrbracket / (f)$ ($f \in \mathfrak{n}^e$, $e \ge 1$) has no
   nonzerodivisors of the form $\alpha x + \beta y$, then $\mathfrak{m}^e$ cannot be contained in
   any principal ideal $(z) \subseteq \mathfrak{m}$, together with concrete linear-zerodivisor
   verifications over finite fields (`forall_linear_not_isSMulRegular_linearProduct`) and over
   $\mathbb{F}_2$ (`forall_linear_not_isSMulRegular_fermatHypersurface_zmod2`).
3. **Fermat-node telescoping reduction**:
   `not_ringChar_dvd_one_add_neg_two_pow_iff`,
   `one_add_neg_two_pow_ne_zero_of_ringChar_eq_zero`,
   `maximalIdeal_pow_fermatHypersurface_eq`, `maximalIdeal_pow_fermatHypersurface_le_span`,
   `ringChar_ne_two_and_one_add_neg_two_pow_prime_pow_ne_zero`, and
   `maximalIdeal_pow_fermatHypersurface_charP_eq` establish the identity
   $\mathfrak{m}^{n+2} = (x + 2y)\mathfrak{m}^{n+1}$ in
   $k\llbracket x, y \rrbracket / (xy(x^n + y^n))$ when $\mathrm{char}\,k \ne 2$ and
   $\mathrm{char}\,k \nmid 1 + (-2)^n$, and specialize it to characteristic $p > 2$ at exponent
   $p^n$.

## Main declarations

- `colon_pair_eq_of_isWeaklyRegular`, `not_colon_le_self`,
  `order_add_le_succ_of_maximalIdeal_pow_le_span_pair`,
  `quotient_order_add_le_succ_of_maximalIdeal_pow_le_span_singleton`
- `not_maximalIdeal_pow_le_span_pair_of_forall_linear_not_isSMulRegular`,
  `not_maximalIdeal_pow_quotient_le_span_singleton_of_forall_linear_not_isSMulRegular`,
  `forall_linear_not_isSMulRegular_linearProduct`,
  `forall_linear_not_isSMulRegular_fermatHypersurface_zmod2`
- `not_ringChar_dvd_one_add_neg_two_pow_iff`,
  `one_add_neg_two_pow_ne_zero_of_ringChar_eq_zero`,
  `maximalIdeal_pow_fermatHypersurface_eq`,
  `maximalIdeal_pow_fermatHypersurface_le_span`,
  `ringChar_ne_two_and_one_add_neg_two_pow_prime_pow_ne_zero`,
  `maximalIdeal_pow_fermatHypersurface_charP_eq`

## Source correspondence

- Section 3 (`main.tex`, lines 161–213):
  - Lemma 3.1 order inequality ($e + r \le g + 1$):
    `colon_pair_eq_of_isWeaklyRegular`, `not_colon_le_self`,
    `order_add_le_succ_of_maximalIdeal_pow_le_span_pair`,
    `quotient_order_add_le_succ_of_maximalIdeal_pow_le_span_singleton`.
  - Lemma 3.4 linear-form obstruction (and its finite-field / $\mathbb{F}_2$ hypotheses in
    Propositions 3.5 and 3.12):
    `not_maximalIdeal_pow_le_span_pair_of_forall_linear_not_isSMulRegular`,
    `not_maximalIdeal_pow_quotient_le_span_singleton_of_forall_linear_not_isSMulRegular`,
    `forall_linear_not_isSMulRegular_linearProduct`,
    `forall_linear_not_isSMulRegular_fermatHypersurface_zmod2`.
  - Proposition 3.7 and Corollary 3.8 maximal-ideal reduction:
    `not_ringChar_dvd_one_add_neg_two_pow_iff`,
    `one_add_neg_two_pow_ne_zero_of_ringChar_eq_zero`,
    `maximalIdeal_pow_fermatHypersurface_eq`,
    `maximalIdeal_pow_fermatHypersurface_le_span`,
    `ringChar_ne_two_and_one_add_neg_two_pow_prime_pow_ne_zero`,
    `maximalIdeal_pow_fermatHypersurface_charP_eq`.
-/

public section

namespace Papers.arxiv_2308_14932

open IsLocalRing Pointwise

/-! ### 1. Wiebe's $2 \times 2$ Jacobian Colon Formula and Bivariate Order Bound -/

section WiebeColonOrderBound

private lemma eq_mul_of_isWeaklyRegular_pair {S : Type*} [CommRing S] {a b m n : S}
    (h : RingTheory.Sequence.IsWeaklyRegular S [a, b]) (hmn : m * a + n * b = 0) :
    ∃ c : S, m = -c * b ∧ n = c * a := by
  obtain ⟨ha, hb⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff S a [b]).mp h
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hb
  let N : Submodule S S := a • (⊤ : Submodule S S)
  let q : S →ₗ[S] QuotSMulTop a S := N.mkQ
  have hbn : b • q n = b • (0 : QuotSMulTop a S) := by
    rw [smul_zero, ← q.map_smul]
    change N.mkQ (b • n) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine (Submodule.mem_smul_pointwise_iff_exists (b • n) a (⊤ : Submodule S S)).mpr
      ⟨-m, Submodule.mem_top, ?_⟩
    change a * (-m) = b * n
    linear_combination -hmn
  have hn0 : N.mkQ n = 0 := hb hbn
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hn0
  change n ∈ a • (⊤ : Submodule S S) at hn0
  obtain ⟨c, -, hnc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hn0
  have hnc' : n = c * a := by
    change a * c = n at hnc
    linear_combination -hnc
  refine ⟨c, ?_, hnc'⟩
  have hma : a • m = a • (-c * b) := by
    change a * m = a * (-c * b)
    rw [hnc'] at hmn
    linear_combination hmn
  exact ha hma

private lemma mem_span_triple {S : Type*} [CommRing S] {a b d : S} (p q r : S) :
    p * a + q * b + r * d ∈ Ideal.span {a, b, d} := by
  have ha : p * a ∈ Ideal.span {a, b, d} :=
    Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_insert a _))
  have hb : q * b ∈ Ideal.span {a, b, d} :=
    Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert b _)))
  have hd : r * d ∈ Ideal.span {a, b, d} :=
    Ideal.mul_mem_left _ r
      (Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)))
  exact Ideal.add_mem _ (Ideal.add_mem _ ha hb) hd

/-- **Wiebe's $2 \times 2$ Jacobian colon formula.** Over any commutative ring $S$, if $[x, y]$
and $[f, \zeta]$ are weakly $S$-regular sequences of length $2$ with $f = f_1 x + f_2 y$ and
$\zeta = \zeta_1 x + \zeta_2 y$, then $((f, \zeta) : (x, y)) = (f, \zeta, f_1 \zeta_2 -
f_2 \zeta_1)$. -/
theorem colon_pair_eq_of_isWeaklyRegular {S : Type*} [CommRing S] {x y f ζ f₁ f₂ ζ₁ ζ₂ : S}
    (hxy : RingTheory.Sequence.IsWeaklyRegular S [x, y])
    (hfζ : RingTheory.Sequence.IsWeaklyRegular S [f, ζ])
    (hf : f = f₁ * x + f₂ * y) (hζ : ζ = ζ₁ * x + ζ₂ * y) :
    (Ideal.span {f, ζ}).colon (Ideal.span {x, y} : Set S) =
      Ideal.span {f, ζ, f₁ * ζ₂ - f₂ * ζ₁} := by
  rw [Submodule.colon_span]
  let Δ : S := f₁ * ζ₂ - f₂ * ζ₁
  refine le_antisymm (fun r hr ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hrx : r * x ∈ Ideal.span {f, ζ} :=
      Submodule.mem_colon.mp hr x (Set.mem_insert x {y})
    have hry : r * y ∈ Ideal.span {f, ζ} :=
      Submodule.mem_colon.mp hr y (Set.mem_insert_of_mem x rfl)
    obtain ⟨a₁, b₁, hrx_eq⟩ := Ideal.mem_span_pair.mp hrx
    obtain ⟨a₂, b₂, hry_eq⟩ := Ideal.mem_span_pair.mp hry
    have hrel : (a₁ * y - a₂ * x) * f + (b₁ * y - b₂ * x) * ζ = 0 := by
      linear_combination y * hrx_eq - x * hry_eq
    obtain ⟨c, ha_rel, hb_rel⟩ := eq_mul_of_isWeaklyRegular_pair hfζ hrel
    have hb_xy : (-b₂ - c * f₁) * x + (b₁ - c * f₂) * y = 0 := by
      rw [hf] at hb_rel
      linear_combination hb_rel
    obtain ⟨u, -, hbu⟩ := eq_mul_of_isWeaklyRegular_pair hxy hb_xy
    have ha_xy : (-a₂ + c * ζ₁) * x + (a₁ + c * ζ₂) * y = 0 := by
      rw [hζ] at ha_rel
      linear_combination ha_rel
    obtain ⟨v, -, hav⟩ := eq_mul_of_isWeaklyRegular_pair hxy ha_xy
    have hx_reg : IsSMulRegular S x :=
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff S x [y]).mp hxy).1
    have hmul_x : x • r = x • (v * f + u * ζ + (-c) * Δ) := by
      change x * r = x * (v * f + u * ζ + (-c) * (f₁ * ζ₂ - f₂ * ζ₁))
      have hb₁ : b₁ = c * f₂ + u * x := by linear_combination hbu
      have ha₁ : a₁ = -c * ζ₂ + v * x := by linear_combination hav
      linear_combination -hrx_eq + (ha₁ * f + hb₁ * ζ) - c * ζ₂ * hf + c * f₂ * hζ
    rw [hx_reg hmul_x]
    exact mem_span_triple v u (-c)
  · rintro z (hzf | hzζ | hΔ)
    · rw [hzf]
      exact Ideal.le_colon (Ideal.subset_span (Set.mem_insert f {ζ}))
    · rw [hzζ]
      exact Ideal.le_colon (Ideal.subset_span (Set.mem_insert_of_mem f rfl))
    · rw [Set.mem_singleton_iff.mp hΔ]
      refine Submodule.mem_colon.mpr ?_
      rintro s (hsx | hsy)
      · rw [hsx]
        change Δ * x ∈ Ideal.span {f, ζ}
        have hΔx : Δ * x = ζ₂ * f + (-f₂) * ζ := by
          dsimp only [Δ]
          linear_combination -ζ₂ * hf + f₂ * hζ
        rw [hΔx]
        exact Ideal.mem_span_pair.mpr ⟨ζ₂, -f₂, rfl⟩
      · rw [Set.mem_singleton_iff.mp hsy]
        change Δ * y ∈ Ideal.span {f, ζ}
        have hΔy : Δ * y = (-ζ₁) * f + f₁ * ζ := by
          dsimp only [Δ]
          linear_combination ζ₁ * hf - f₁ * hζ
        rw [hΔy]
        exact Ideal.mem_span_pair.mpr ⟨-ζ₁, f₁, rfl⟩

/-- Over any commutative ring $S$, if $\mathfrak{n} \ne \top$ and $\mathfrak{n}^g \subseteq J
\subseteq \mathfrak{n}$, then $(J : \mathfrak{n}) \not\subseteq J$. -/
theorem not_colon_le_self {S : Type*} [CommRing S] {𝔫 J : Ideal S} (h𝔫 : 𝔫 ≠ ⊤)
    (hJ : J ≤ 𝔫) {g : ℕ} (hg : 𝔫 ^ g ≤ J) :
    ¬ (J.colon (𝔫 : Set S) ≤ J) := by
  intro hcol
  induction g with
  | zero =>
    apply h𝔫
    rw [pow_zero, Ideal.one_eq_top] at hg
    exact top_le_iff.mp (hg.trans hJ)
  | succ k ih =>
    refine ih fun u hu ↦ hcol (Submodule.mem_colon.mpr fun x hx ↦ ?_)
    rw [smul_eq_mul]
    rw [pow_succ] at hg
    exact hg (Ideal.mul_mem_mul hu hx)

private lemma maximalIdeal_fin_two_eq_span_pair (k : Type*) [Field k] :
    maximalIdeal (MvPowerSeries (Fin 2) k) =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1} := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X]
  congr 1
  ext φ
  simp [Fin.exists_fin_two, eq_comm]

private lemma ofList_pair_eq_span_pair {S : Type*} [Semiring S] (a b : S) :
    Ideal.ofList [a, b] = Ideal.span {a, b} := by
  rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]

private lemma exists_mul_add_mul_of_mem_mul_span_pair {S : Type*} [CommRing S] (J : Ideal S)
    (x y : S) {u : S} (hu : u ∈ J * Ideal.span {x, y}) :
    ∃ a ∈ J, ∃ b ∈ J, u = a * x + b * y := by
  refine Submodule.mul_induction_on hu (fun p hp q hq ↦ ?_) ?_
  · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hq
    exact ⟨p * c, J.mul_mem_right c hp, p * d, J.mul_mem_right d hp, by ring⟩
  · rintro u₁ u₂ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ + a₂, J.add_mem ha₁ ha₂, b₁ + b₂, J.add_mem hb₁ hb₂, by ring⟩

/-- **Bivariate power-series order bound.** In $S = k\llbracket X_0, X_1 \rrbracket$ over a field
$k$, if $1 \le e$, $f \in \mathfrak{n}^e$, $1 \le r$, $\zeta \in \mathfrak{n}^r$, $1 \le g$, and
$\mathfrak{n}^g \subseteq (f, \zeta)$, then $e + r \le g + 1$. -/
theorem order_add_le_succ_of_maximalIdeal_pow_le_span_pair {k : Type*} [Field k]
    {e r g : ℕ} {f ζ : MvPowerSeries (Fin 2) k}
    (he : 1 ≤ e) (hf : f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ e)
    (hr : 1 ≤ r) (hζ : ζ ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ r)
    (hg : 1 ≤ g) (hpow : maximalIdeal (MvPowerSeries (Fin 2) k) ^ g ≤ Ideal.span {f, ζ}) :
    e + r ≤ g + 1 := by
  let S := MvPowerSeries (Fin 2) k
  let 𝔫 : Ideal S := maximalIdeal S
  let _ : TauCeti.Ring.IsCohenMacaulay S :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hdimS : ringKrullDim S = (2 : ℕ) := MvPowerSeries.ringKrullDim_fin_of_field k 2
  have h𝔫_span : 𝔫 = Ideal.span {(MvPowerSeries.X 0 : S), MvPowerSeries.X 1} :=
    maximalIdeal_fin_two_eq_span_pair k
  have hrad_𝔫 : 𝔫.radical = 𝔫 := (maximalIdeal.isMaximal S).isPrime.radical
  have hsop_xy : IsListSystemOfParameters S [MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X 1] := by
    rw [isListSystemOfParameters_iff_ofList, ofList_pair_eq_span_pair, ← h𝔫_span, hrad_𝔫]
    exact ⟨inferInstance, rfl, hdimS.symm⟩
  have hf_𝔫 : f ∈ 𝔫 := (Ideal.pow_le_self (by omega : e ≠ 0)) hf
  have hζ_𝔫 : ζ ∈ 𝔫 := (Ideal.pow_le_self (by omega : r ≠ 0)) hζ
  have hJ_le : Ideal.span {f, ζ} ≤ 𝔫 :=
    Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨hf_𝔫, hζ_𝔫⟩)
  have hrad_fζ : (Ideal.span {f, ζ}).radical = 𝔫 := by
    refine le_antisymm ((Ideal.radical_mono hJ_le).trans_eq hrad_𝔫) ?_
    calc 𝔫 = (𝔫 ^ g).radical := by rw [Ideal.radical_pow 𝔫 (by omega : g ≠ 0), hrad_𝔫]
      _ ≤ (Ideal.span {f, ζ}).radical := Ideal.radical_mono hpow
  have hsop_fζ : IsListSystemOfParameters S [f, ζ] := by
    rw [isListSystemOfParameters_iff_ofList, ofList_pair_eq_span_pair, hrad_fζ]
    exact ⟨inferInstance, rfl, hdimS.symm⟩
  have hreg_xy :
      RingTheory.Sequence.IsWeaklyRegular S [MvPowerSeries.X (0 : Fin 2), MvPowerSeries.X 1] :=
    hsop_xy.isRegular.toIsWeaklyRegular
  have hreg_fζ : RingTheory.Sequence.IsWeaklyRegular S [f, ζ] :=
    hsop_fζ.isRegular.toIsWeaklyRegular
  have hf_mul : f ∈ 𝔫 ^ (e - 1) * Ideal.span {(MvPowerSeries.X 0 : S), MvPowerSeries.X 1} := by
    rwa [← h𝔫_span, ← pow_succ, Nat.sub_add_cancel he]
  obtain ⟨f₁, hf₁, f₂, hf₂, hf_eq⟩ := exists_mul_add_mul_of_mem_mul_span_pair _ _ _ hf_mul
  have hζ_mul : ζ ∈ 𝔫 ^ (r - 1) * Ideal.span {(MvPowerSeries.X 0 : S), MvPowerSeries.X 1} := by
    rwa [← h𝔫_span, ← pow_succ, Nat.sub_add_cancel hr]
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hζ_eq⟩ := exists_mul_add_mul_of_mem_mul_span_pair _ _ _ hζ_mul
  have hcolon := colon_pair_eq_of_isWeaklyRegular hreg_xy hreg_fζ hf_eq hζ_eq
  rw [← h𝔫_span] at hcolon
  have hnot_le := not_colon_le_self (maximalIdeal.isMaximal S).ne_top hJ_le hpow
  let Δ : S := f₁ * ζ₂ - f₂ * ζ₁
  have hΔ_notMem : Δ ∉ Ideal.span {f, ζ} := fun hΔ ↦ hnot_le <| by
    rw [hcolon]
    refine Ideal.span_le.mpr ?_
    rintro u (huf | huζ | hu)
    · rw [huf]
      exact Ideal.subset_span (Set.mem_insert f {ζ})
    · rw [huζ]
      exact Ideal.subset_span (Set.mem_insert_of_mem f rfl)
    · exact (Set.mem_singleton_iff.mp hu) ▸ hΔ
  have hΔ_pow : Δ ∈ 𝔫 ^ (e + r - 2) := by
    have hdeg : (e - 1) + (r - 1) = e + r - 2 := by omega
    rw [← hdeg, pow_add]
    exact Submodule.sub_mem _ (Ideal.mul_mem_mul hf₁ hζ₂) (Ideal.mul_mem_mul hf₂ hζ₁)
  by_contra hgt
  have hgle : g ≤ e + r - 2 := by omega
  exact hΔ_notMem (hpow ((Ideal.pow_le_pow_right hgle) hΔ_pow))

/-- Quotient-level companion to `order_add_le_succ_of_maximalIdeal_pow_le_span_pair`: in
$R = k\llbracket X_0, X_1 \rrbracket / (f)$ with $f \in \mathfrak{n}^e$ ($1 \le e$), if $z \in
\mathfrak{m}^r$ ($1 \le r$) satisfies $\mathfrak{m}^g \subseteq (z)$ ($1 \le g$), then
$e + r \le g + 1$. -/
theorem quotient_order_add_le_succ_of_maximalIdeal_pow_le_span_singleton {k : Type*} [Field k]
    {e r g : ℕ} {f : MvPowerSeries (Fin 2) k}
    (he : 1 ≤ e) (hf : f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ e)
    {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hr : 1 ≤ r)
    (hz : z ∈ (maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f})) ^ r)
    (hg : 1 ≤ g)
    (hpow : (maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f})) ^ g ≤
      Ideal.span {z}) :
    e + r ≤ g + 1 := by
  let S := MvPowerSeries (Fin 2) k
  let π : S →+* S ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f})
  rw [← Ideal.map_pow] at hz
  obtain ⟨ζ, hζ, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hz
  refine order_add_le_succ_of_maximalIdeal_pow_le_span_pair he hf hr hζ hg (fun u hu ↦ ?_)
  have hπu : π u ∈ Ideal.span {π ζ} := by
    have hmap : π u ∈ ((maximalIdeal S).map π) ^ g := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem π hu
    exact hpow hmap
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hπu
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem_f : u - b * ζ ∈ Ideal.span {f} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq, mul_comm, sub_self]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem_f
  refine Ideal.mem_span_pair.mpr ⟨a, b, ?_⟩
  linear_combination -ha

end WiebeColonOrderBound

/-! ### 2. Discrete-Valuation / Nakayama Obstruction Without Linear Nonzerodivisors -/

section LinearObstruction

private lemma mem_maximalIdeal_pow_iff_le_order {k : Type*} [Field k] (m : ℕ)
    (u : MvPowerSeries (Fin 2) k) :
    u ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ m ↔ (m : ℕ∞) ≤ u.order := by
  let S := MvPowerSeries (Fin 2) k
  refine ⟨fun hu ↦ ?_, fun hord ↦ ?_⟩
  · induction m generalizing u with
    | zero => exact zero_le
    | succ n ih =>
      rw [pow_succ] at hu
      refine Submodule.mul_induction_on hu (fun p hp q hq ↦ ?_) (fun a b ha hb ↦ ?_)
      · have hq0 : MvPowerSeries.constantCoeff q = 0 := by
          have hm := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hq
          rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hm
        have hq1 : (1 : ℕ∞) ≤ q.order :=
          MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hq0
        calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
          _ ≤ p.order + q.order := add_le_add (ih p hp) hq1
          _ ≤ (p * q).order := MvPowerSeries.le_order_mul
      · exact (le_inf ha hb).trans MvPowerSeries.min_order_le_add
  · induction m generalizing u with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      let u₀ : S := fun e ↦ MvPowerSeries.coeff (e + Finsupp.single (0 : Fin 2) 1) u
      let u₁ : S := fun e ↦
        if e 0 = 0 then MvPowerSeries.coeff (e + Finsupp.single (1 : Fin 2) 1) u else 0
      have hdecomp : u = MvPowerSeries.X 0 * u₀ + MvPowerSeries.X 1 * u₁ := by
        ext d
        rw [map_add, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
          MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul, one_mul]
        by_cases hd0 : d 0 = 0
        · have hn0 : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ d) := by
            rw [Finsupp.single_le_iff, hd0]
            exact Nat.not_succ_le_zero 0
          rw [ite_eq_right hn0, zero_add]
          by_cases hd1 : d 1 = 0
          · have hn1 : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ d) := by
              rw [Finsupp.single_le_iff, hd1]
              exact Nat.not_succ_le_zero 0
            rw [ite_eq_right hn1]
            have hd_zero : d = 0 := by
              ext i
              fin_cases i <;> simp [hd0, hd1]
            rw [hd_zero]
            refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
            simp
          · have hle1 : Finsupp.single (1 : Fin 2) 1 ≤ d :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd1)
            rw [ite_eq_left hle1]
            let d₁ : Fin 2 →₀ ℕ := d - Finsupp.single (1 : Fin 2) 1
            have hcoeff1 : MvPowerSeries.coeff d₁ u₁ =
                if d₁ 0 = 0 then
                  MvPowerSeries.coeff (d₁ + Finsupp.single (1 : Fin 2) 1) u
                else 0 := rfl
            have hsub0 : d₁ 0 = 0 := by simp [d₁, hd0]
            change MvPowerSeries.coeff d u = MvPowerSeries.coeff d₁ u₁
            rw [hcoeff1, ite_eq_left hsub0, tsub_add_cancel_of_le hle1]
        · have hle0 : Finsupp.single (0 : Fin 2) 1 ≤ d :=
            Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd0)
          rw [ite_eq_left hle0]
          let d₀ : Fin 2 →₀ ℕ := d - Finsupp.single (0 : Fin 2) 1
          have hcoeff0 : MvPowerSeries.coeff d₀ u₀ =
              MvPowerSeries.coeff (d₀ + Finsupp.single (0 : Fin 2) 1) u := rfl
          change MvPowerSeries.coeff d u = MvPowerSeries.coeff d₀ u₀ + _
          rw [hcoeff0, tsub_add_cancel_of_le hle0]
          by_cases hle1 : Finsupp.single (1 : Fin 2) 1 ≤ d
          · rw [ite_eq_left hle1]
            let d₁ : Fin 2 →₀ ℕ := d - Finsupp.single (1 : Fin 2) 1
            have hcoeff1 : MvPowerSeries.coeff d₁ u₁ =
                if d₁ 0 = 0 then
                  MvPowerSeries.coeff (d₁ + Finsupp.single (1 : Fin 2) 1) u
                else 0 := rfl
            have hsub_ne : d₁ 0 ≠ 0 := by simpa [d₁] using hd0
            change MvPowerSeries.coeff d u = MvPowerSeries.coeff d u + MvPowerSeries.coeff d₁ u₁
            rw [hcoeff1, ite_eq_right hsub_ne, add_zero]
          · rw [ite_eq_right hle1, add_zero]
      have hu₀_ord : (n : ℕ∞) ≤ u₀.order := by
        refine MvPowerSeries.nat_le_order fun e he ↦ ?_
        change MvPowerSeries.coeff (e + Finsupp.single 0 1) u = 0
        refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
        have hdeg : (e + Finsupp.single (0 : Fin 2) 1).degree = e.degree + 1 := by
          simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
          omega
        rw [hdeg]
        exact_mod_cast Nat.add_lt_add_right he 1
      have hu₁_ord : (n : ℕ∞) ≤ u₁.order := by
        refine MvPowerSeries.nat_le_order fun e he ↦ ?_
        change (if e 0 = 0 then MvPowerSeries.coeff (e + Finsupp.single 1 1) u else 0) = 0
        split_ifs with he0
        · refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
          have hdeg : (e + Finsupp.single (1 : Fin 2) 1).degree = e.degree + 1 := by
            simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
            omega
          rw [hdeg]
          exact_mod_cast Nat.add_lt_add_right he 1
        · rfl
      rw [hdecomp, pow_succ']
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul (MvPowerSeries.X_mem_maximalIdeal k 0) (ih u₀ hu₀_ord))
        (Ideal.mul_mem_mul (MvPowerSeries.X_mem_maximalIdeal k 1) (ih u₁ hu₁_ord))

/-- **DVR / Nakayama obstruction without linear nonzerodivisors.** In
$S = k\llbracket X_0, X_1 \rrbracket$ over a field $k$, suppose $1 \le e$, $f \in \mathfrak{n}^e$,
and no linear combination $\alpha X_0 + \beta X_1$ ($\alpha, \beta \in k$) induces a regular
element on $S / (f)$. Then for every $\zeta \in \mathfrak{n} \setminus \mathfrak{n}^2$,
$\mathfrak{n}^e \not\subseteq (f, \zeta)$. -/
theorem not_maximalIdeal_pow_le_span_pair_of_forall_linear_not_isSMulRegular {k : Type*} [Field k]
    {e : ℕ} {f : MvPowerSeries (Fin 2) k}
    (he : 1 ≤ e) (hfe : f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ e)
    (hlin : ∀ α β : k,
      ¬ IsSMulRegular (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f})
          (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1)))
    {ζ : MvPowerSeries (Fin 2) k}
    (hζ1 : ζ ∈ maximalIdeal (MvPowerSeries (Fin 2) k))
    (hζ2 : ζ ∉ maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2) :
    ¬ (maximalIdeal (MvPowerSeries (Fin 2) k) ^ e ≤ Ideal.span {f, ζ}) := by
  intro hsub
  let S := MvPowerSeries (Fin 2) k
  let 𝔫 : Ideal S := maximalIdeal S
  let a : k := MvPowerSeries.coeff (Finsupp.single 0 1) ζ
  let b : k := MvPowerSeries.coeff (Finsupp.single 1 1) ζ
  let L : S := MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1
  have h01_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hLζ : L - ζ ∈ 𝔫 ^ 2 := by
    rw [mem_maximalIdeal_pow_iff_le_order]
    refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
    have hd_sum : d 0 + d 1 < 2 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hd
    rcases (by omega :
      (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hd_eq : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hd_eq, map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff]
      have hζ0 : MvPowerSeries.constantCoeff ζ = 0 := by
        have hm := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hζ1
        rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hm
      simp [L, hζ0]
    · have hd_eq : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hd_eq, map_sub]
      simp [L, a, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, h01_ne]
    · have hd_eq : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hd_eq, map_sub]
      simp [L, b, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, h01_ne.symm]
  have hL1 : L ∈ 𝔫 := by
    have hLζ1 : L - ζ ∈ 𝔫 := Ideal.pow_le_self (by decide : 2 ≠ 0) hLζ
    simpa using 𝔫.add_mem hLζ1 hζ1
  have hL2 : L ∉ 𝔫 ^ 2 := fun hL_sq ↦ by
    have hζ_eq : ζ = L - (L - ζ) := by ring
    exact hζ2 (hζ_eq ▸ (𝔫 ^ 2).sub_mem hL_sq hLζ)
  have hfL : f ∈ Ideal.span {L} := by
    by_contra hf_notMem
    have hreg_nzd := TauCeti.IsRegularLocalRing.apply_mem_nonZeroDivisors_of_ker_eq_span hL2
      hf_notMem (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective Ideal.mk_ker
    refine hlin a b fun u v huv ↦ ?_
    change Ideal.Quotient.mk (Ideal.span {f}) L * u =
      Ideal.Quotient.mk (Ideal.span {f}) L * v at huv
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hreg_nzd (u - v)
      (by linear_combination huv))
  obtain ⟨g₀, hfg₀⟩ := Ideal.mem_span_singleton.mp hfL
  have hL_ord1 : L.order = 1 := by
    have hge1 : (1 : ℕ∞) ≤ L.order :=
      (mem_maximalIdeal_pow_iff_le_order 1 L).mp (by rwa [pow_one])
    have hnot2 : ¬ ((2 : ℕ∞) ≤ L.order) :=
      mt (mem_maximalIdeal_pow_iff_le_order 2 L).mpr hL2
    cases hord : L.order with
    | top => exact absurd le_top (hord ▸ hnot2)
    | coe m =>
      rw [hord] at hge1 hnot2
      have hm1 : 1 ≤ m := by exact_mod_cast hge1
      have hm2 : ¬ 2 ≤ m := by exact_mod_cast hnot2
      have hm_eq : m = 1 := by omega
      exact_mod_cast hm_eq
  have hg₀_mem : g₀ ∈ 𝔫 ^ (e - 1) := by
    rw [mem_maximalIdeal_pow_iff_le_order]
    have hf_ord : (e : ℕ∞) ≤ f.order := (mem_maximalIdeal_pow_iff_le_order e f).mp hfe
    rw [hfg₀, MvPowerSeries.order_mul, hL_ord1] at hf_ord
    have he_cast : (e : ℕ∞) = 1 + ((e - 1 : ℕ) : ℕ∞) := by
      have : 1 + (e - 1) = e := by omega
      exact_mod_cast this.symm
    rw [he_cast] at hf_ord
    exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hf_ord
  let R' := S ⧸ Ideal.span {ζ}
  let π : S →+* R' := Ideal.Quotient.mk (Ideal.span {ζ})
  let _ : IsRegularLocalRing R' := TauCeti.IsRegularLocalRing.quotient_span_singleton hζ1 hζ2
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hζ2 (h0 ▸ zero_mem _)
  have hdimS : ringKrullDim S = 2 :=
    (MvPowerSeries.ringKrullDim_fin_of_field k 2).trans Nat.cast_ofNat
  have hdimR' : ringKrullDim R' = 1 :=
    TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdimS hζ1
      (mem_nonZeroDivisors_of_ne_zero hζ0)
  have hmax_ne_bot : maximalIdeal R' ≠ ⊥ := fun hbot ↦ by
    have hfield : IsField R' := isField_iff_maximalIdeal_eq.mpr hbot
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hfield).symm.trans hdimR')
  have hmap_max : 𝔫.map π = maximalIdeal R' :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hπζ : π ζ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ζ)
  have hπL : π L ∈ maximalIdeal R' ^ 2 := by
    have hmem : π (L - ζ) ∈ (𝔫 ^ 2).map π := Ideal.mem_map_of_mem π hLζ
    rwa [map_sub, hπζ, sub_zero, Ideal.map_pow, hmap_max] at hmem
  have hπg₀ : π g₀ ∈ maximalIdeal R' ^ (e - 1) := by
    have hmem : π g₀ ∈ (𝔫 ^ (e - 1)).map π := Ideal.mem_map_of_mem π hg₀_mem
    rwa [Ideal.map_pow, hmap_max] at hmem
  have hπf : π f ∈ maximalIdeal R' ^ (e + 1) := by
    have hdeg : 2 + (e - 1) = e + 1 := by omega
    rw [hfg₀, map_mul, ← hdeg, pow_add]
    exact Ideal.mul_mem_mul hπL hπg₀
  have hle_smul : maximalIdeal R' ^ e ≤ maximalIdeal R' • maximalIdeal R' ^ e := by
    calc maximalIdeal R' ^ e
        = (𝔫 ^ e).map π := by rw [Ideal.map_pow, hmap_max]
      _ ≤ (Ideal.span {f, ζ}).map π := Ideal.map_mono hsub
      _ ≤ Ideal.span {π f} := by
          rw [Ideal.map_span]
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨u, huf | hu, rfl⟩
          · rw [huf]
            exact Ideal.mem_span_singleton_self (π f)
          · rw [Set.mem_singleton_iff.mp hu, hπζ]
            exact zero_mem _
      _ ≤ maximalIdeal R' ^ (e + 1) := (Ideal.span_singleton_le_iff_mem _).mpr hπf
      _ = maximalIdeal R' • maximalIdeal R' ^ e := by rw [pow_succ', smul_eq_mul]
  have hpow_bot : maximalIdeal R' ^ e = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R') (maximalIdeal R' ^ e)
      (IsNoetherian.noetherian _) hle_smul (ringJacobson_eq_maximalIdeal R').ge
  apply hmax_ne_bot
  rw [eq_bot_iff]
  intro m hm
  have hme : m ^ e = 0 := by
    rw [← Ideal.mem_bot, ← hpow_bot]
    exact Ideal.pow_mem_pow hm e
  exact (pow_eq_zero_iff (by omega : e ≠ 0)).mp hme

/-- Combined Wiebe + DVR obstruction at the quotient level: in
$R = k\llbracket X_0, X_1 \rrbracket / (f)$ with $1 \le e$ and $f \in \mathfrak{n}^e$, if no
$\alpha X_0 + \beta X_1$ is regular on $R$, then for *every* $z \in \mathfrak{m}$ (of arbitrary
order), $\mathfrak{m}^e \not\subseteq (z)$. -/
theorem not_maximalIdeal_pow_quotient_le_span_singleton_of_forall_linear_not_isSMulRegular
    {k : Type*} [Field k] {e : ℕ} {f : MvPowerSeries (Fin 2) k}
    (he : 1 ≤ e) (hfe : f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ e)
    (hlin : ∀ α β : k,
      ¬ IsSMulRegular (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f})
          (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1)))
    {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hz : z ∈ (maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f}))) :
    ¬ ((maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f})) ^ e ≤
      Ideal.span {z}) := by
  intro hpow
  let S := MvPowerSeries (Fin 2) k
  let π : S →+* S ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f})
  have hz_not_sq : z ∉ ((maximalIdeal S).map π) ^ 2 := fun hz2 ↦ by
    have hbound := quotient_order_add_le_succ_of_maximalIdeal_pow_le_span_singleton he hfe
      (by decide : 1 ≤ 2) hz2 he hpow
    omega
  obtain ⟨ζ, hζ1, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hz
  have hζ2 : ζ ∉ maximalIdeal S ^ 2 := fun hζ_sq ↦ by
    apply hz_not_sq
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem π hζ_sq
  refine not_maximalIdeal_pow_le_span_pair_of_forall_linear_not_isSMulRegular he hfe hlin hζ1 hζ2
    fun u hu ↦ ?_
  have hπu : π u ∈ Ideal.span {π ζ} := by
    have hmap : π u ∈ ((maximalIdeal S).map π) ^ e := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem π hu
    exact hpow hmap
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hπu
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem_f : u - b * ζ ∈ Ideal.span {f} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq, mul_comm, sub_self]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem_f
  refine Ideal.mem_span_pair.mpr ⟨a, b, ?_⟩
  linear_combination -ha

private lemma not_isSMulRegular_quotient_of_eq_zero_or_dvd {k : Type*} [Field k]
    {f L : MvPowerSeries (Fin 2) k}
    (hf_max : f ∈ maximalIdeal (MvPowerSeries (Fin 2) k)) (hf0 : f ≠ 0)
    (hL_max : L ∈ maximalIdeal (MvPowerSeries (Fin 2) k)) (hL : L = 0 ∨ L ∣ f) :
    ¬ IsSMulRegular (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
      (Ideal.Quotient.mk (Ideal.span {f}) L) := by
  let S := MvPowerSeries (Fin 2) k
  let π : S →+* S ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f})
  intro hreg
  rcases hL with hL0 | ⟨q, hfq⟩
  · have hne_top : Ideal.span {f} ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hf_max)
    have : Nontrivial (S ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hne_top
    have h01 : π L • (1 : S ⧸ Ideal.span {f}) = π L • (0 : S ⧸ Ideal.span {f}) := by simp [hL0]
    exact one_ne_zero (hreg h01)
  · have hq_notMem : q ∉ Ideal.span {f} := fun hq_mem ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq_mem
      have h1 : f * 1 = f * (L * c) := by
        rw [mul_one]
        linear_combination hfq
      have hLc : 1 = L * c := mul_left_cancel₀ hf0 h1
      exact notMem_maximalIdeal.mpr (IsUnit.of_mul_eq_one c hLc.symm) hL_max
    have hmul : π L • π q = π L • (0 : S ⧸ Ideal.span {f}) := by
      rw [smul_zero]
      change π L * π q = 0
      rw [← map_mul, ← hfq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self f
    exact hq_notMem (Ideal.Quotient.eq_zero_iff_mem.mp (hreg hmul))

/-- Over any finite field $k$, no linear form $\alpha X_0 + \beta X_1$ in
$k\llbracket X_0, X_1 \rrbracket$ induces a regular element modulo
$X_1 \prod_{\gamma \in k} (X_0 + \gamma X_1)$. -/
theorem forall_linear_not_isSMulRegular_linearProduct (k : Type*) [Field k] [Fintype k]
    (α β : k) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 1 * ∏ γ : k, (MvPowerSeries.X 0 + MvPowerSeries.C γ * MvPowerSeries.X 1)
    ¬ IsSMulRegular (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
      (Ideal.Quotient.mk (Ideal.span {f})
        (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1)) := by
  dsimp only
  let S := MvPowerSeries (Fin 2) k
  let P : S := ∏ γ : k, (MvPowerSeries.X 0 + MvPowerSeries.C γ * MvPowerSeries.X 1)
  let f : S := MvPowerSeries.X 1 * P
  let L : S := MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1
  have h01_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hf_max : f ∈ maximalIdeal S :=
    Ideal.mul_mem_right _ _ (MvPowerSeries.X_mem_maximalIdeal k 1)
  have hL_max : L ∈ maximalIdeal S :=
    (maximalIdeal S).add_mem
      (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal k 0))
      (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal k 1))
  have hf0 : f ≠ 0 := by
    refine mul_ne_zero (MvPowerSeries.prime_X k (1 : Fin 2)).ne_zero ?_
    refine Finset.prod_ne_zero_iff.mpr fun γ _ ↦ fun h0 ↦ ?_
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h0
    simp [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, h01_ne] at hc
  refine not_isSMulRegular_quotient_of_eq_zero_or_dvd hf_max hf0 hL_max ?_
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · exact Or.inl (by simp [hα, hβ])
    · refine Or.inr ⟨MvPowerSeries.C β⁻¹ * P, ?_⟩
      have hβ1 : MvPowerSeries.C β * MvPowerSeries.C β⁻¹ = (1 : S) := by
        rw [← map_mul, mul_inv_cancel₀ hβ, map_one]
      have hL_eq : L = MvPowerSeries.C β * MvPowerSeries.X 1 := by simp [L, hα]
      change MvPowerSeries.X 1 * P = L * (MvPowerSeries.C β⁻¹ * P)
      rw [hL_eq]
      calc MvPowerSeries.X 1 * P
          = (MvPowerSeries.C β * MvPowerSeries.C β⁻¹) * (MvPowerSeries.X 1 * P) := by
              rw [hβ1, one_mul]
        _ = MvPowerSeries.C β * MvPowerSeries.X 1 * (MvPowerSeries.C β⁻¹ * P) := by ring
  · refine Or.inr ?_
    let γ₀ : k := α⁻¹ * β
    obtain ⟨Q, hPQ⟩ := Finset.dvd_prod_of_mem
      (fun γ : k ↦ (MvPowerSeries.X 0 + MvPowerSeries.C γ * MvPowerSeries.X 1 : S))
      (Finset.mem_univ γ₀)
    refine ⟨MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1 * Q, ?_⟩
    have hαβ : MvPowerSeries.C α * MvPowerSeries.C γ₀ = (MvPowerSeries.C β : S) := by
      rw [← map_mul, mul_inv_cancel_left₀ hα]
    have hα1 : MvPowerSeries.C α * MvPowerSeries.C α⁻¹ = (1 : S) := by
      rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    have hL_eq : L = MvPowerSeries.C α *
        (MvPowerSeries.X 0 + MvPowerSeries.C γ₀ * MvPowerSeries.X 1) := by
      dsimp only [L]
      rw [mul_add, ← mul_assoc, hαβ]
    change MvPowerSeries.X 1 * P = L * (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1 * Q)
    dsimp only [P]
    rw [hPQ, hL_eq]
    calc MvPowerSeries.X 1 * ((MvPowerSeries.X 0 + MvPowerSeries.C γ₀ * MvPowerSeries.X 1) * Q)
        = (MvPowerSeries.C α * MvPowerSeries.C α⁻¹) *
            (MvPowerSeries.X 1 *
              ((MvPowerSeries.X 0 + MvPowerSeries.C γ₀ * MvPowerSeries.X 1) * Q)) := by
            rw [hα1, one_mul]
      _ = MvPowerSeries.C α * (MvPowerSeries.X 0 + MvPowerSeries.C γ₀ * MvPowerSeries.X 1) *
            (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1 * Q) := by ring

/-- Over $\mathbb{F}_2$ (`ZMod 2`), for every $m \ge 1$, no linear form $\alpha X_0 + \beta X_1$
in $\mathbb{F}_2\llbracket X_0, X_1 \rrbracket$ induces a regular element modulo
$X_0 X_1 (X_0^m + X_1^m)$. -/
theorem forall_linear_not_isSMulRegular_fermatHypersurface_zmod2 {m : ℕ} (hm : 1 ≤ m)
    (α β : ZMod 2) :
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ m + MvPowerSeries.X 1 ^ m)
    ¬ IsSMulRegular (MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f})
      (Ideal.Quotient.mk (Ideal.span {f})
        (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1)) := by
  dsimp only
  let S := MvPowerSeries (Fin 2) (ZMod 2)
  let x : S := MvPowerSeries.X 0
  let y : S := MvPowerSeries.X 1
  let f : S := x * y * (x ^ m + y ^ m)
  let L : S := MvPowerSeries.C α * x + MvPowerSeries.C β * y
  have hf_max : f ∈ maximalIdeal S :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (MvPowerSeries.X_mem_maximalIdeal (ZMod 2) 0))
  have hL_max : L ∈ maximalIdeal S :=
    (maximalIdeal S).add_mem
      (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal (ZMod 2) 0))
      (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal (ZMod 2) 1))
  have hf0 : f ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (MvPowerSeries.prime_X (ZMod 2) (0 : Fin 2)).ne_zero
      (MvPowerSeries.prime_X (ZMod 2) (1 : Fin 2)).ne_zero) fun hsum ↦ ?_
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m)) hsum
    rw [map_add, map_zero, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial] at hc
    have hne : Finsupp.single (0 : Fin 2) m ≠ Finsupp.single (1 : Fin 2) m := fun heq ↦ by
      have h0 := DFunLike.congr_fun heq 0
      simp at h0
      omega
    rw [ite_eq_right hne, add_zero] at hc
    exact one_ne_zero hc
  have hdvd_pow : ∀ t : ℕ, x - y ∣ x ^ t - y ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨x * q + y ^ k, by linear_combination x * hq⟩
  have htwo : (2 : S) = 0 := by
    rw [← map_ofNat MvPowerSeries.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  refine not_isSMulRegular_quotient_of_eq_zero_or_dvd hf_max hf0 hL_max ?_
  rcases hz2 α with rfl | rfl <;> rcases hz2 β with rfl | rfl
  · exact Or.inl (by simp)
  · refine Or.inr ⟨x * (x ^ m + y ^ m), ?_⟩
    change f = L * (x * (x ^ m + y ^ m))
    have hL_eq : L = y := by simp [L]
    rw [hL_eq]
    dsimp only [f]
    ring
  · refine Or.inr ⟨y * (x ^ m + y ^ m), ?_⟩
    change f = L * (y * (x ^ m + y ^ m))
    have hL_eq : L = x := by simp [L]
    rw [hL_eq]
    dsimp only [f]
    ring
  · refine Or.inr ?_
    have hL_eq : L = x - y := by
      have h1 : L = x + y := by simp [L]
      rw [h1]
      calc x + y = x - y + 2 * y := by ring
        _ = x - y := by rw [htwo, zero_mul, add_zero]
    have hpow_eq : x ^ m + y ^ m = x ^ m - y ^ m := by
      calc x ^ m + y ^ m = x ^ m - y ^ m + 2 * y ^ m := by ring
        _ = x ^ m - y ^ m := by rw [htwo, zero_mul, add_zero]
    obtain ⟨q, hq⟩ := hdvd_pow m
    refine ⟨x * y * q, ?_⟩
    change f = L * (x * y * q)
    dsimp only [f]
    rw [hL_eq, hpow_eq, hq]
    ring

end LinearObstruction

/-! ### 3. Fermat-Node Telescoping Reduction -/

section FermatTelescoping

/-- Over any field $k$ and $n \in \mathbb{N}$, $\mathrm{char}\,k \nmid 1 + (-2)^n$ in $\mathbb{Z}$
if and only if $1 + (-2)^n \ne 0$ in $k$. -/
theorem not_ringChar_dvd_one_add_neg_two_pow_iff (k : Type*) [Field k] (n : ℕ) :
    ¬ ((ringChar k : ℤ) ∣ 1 + (-2 : ℤ) ^ n) ↔ (1 + (-2 : k) ^ n) ≠ 0 := by
  have hcast : ((1 + (-2 : ℤ) ^ n : ℤ) : k) = 1 + (-2 : k) ^ n := by push_cast; rfl
  rw [← hcast]
  exact (CharP.intCast_eq_zero_iff k (ringChar k) (1 + (-2 : ℤ) ^ n)).not.symm

/-- Over a field $k$ of characteristic $0$, $1 + (-2)^n \ne 0$ for every $n \ge 1$. -/
theorem one_add_neg_two_pow_ne_zero_of_ringChar_eq_zero {k : Type*} [Field k] {n : ℕ}
    (hn : 1 ≤ n) (hchar : ringChar k = 0) :
    (1 + (-2 : k) ^ n) ≠ 0 := by
  rw [← not_ringChar_dvd_one_add_neg_two_pow_iff, hchar, Nat.cast_zero, zero_dvd_iff]
  intro hsum
  obtain ⟨c, hc⟩ : (-2 : ℤ) ∣ (-2 : ℤ) ^ n := dvd_pow_self (-2 : ℤ) (by omega : n ≠ 0)
  omega

private lemma span_pair_pow_le_of_monomial_mem {R : Type*} [CommRing R] (x y : R)
    {m : ℕ} {J : Ideal R} (hmon : ∀ j ≤ m, x ^ (m - j) * y ^ j ∈ J) :
    Ideal.span {x, y} ^ m ≤ J := by
  induction m generalizing J with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    simpa using hmon 0 le_rfl
  | succ m ih =>
    rw [pow_succ]
    have hcol : Ideal.span {x, y} ^ m ≤ J.colon ({x, y} : Set R) := by
      refine ih fun j hj ↦ Submodule.mem_colon.mpr ?_
      rintro s (hsx | hs)
      · rw [hsx]
        change (x ^ (m - j) * y ^ j) * x ∈ J
        have hdeg : m + 1 - j = (m - j) + 1 := by omega
        have hx_eq : (x ^ (m - j) * y ^ j) * x = x ^ (m + 1 - j) * y ^ j := by
          rw [hdeg, pow_succ]
          ring
        rw [hx_eq]
        exact hmon j (by omega)
      · rw [Set.mem_singleton_iff.mp hs]
        change (x ^ (m - j) * y ^ j) * y ∈ J
        have hdeg : m + 1 - (j + 1) = m - j := by omega
        have hy_eq : (x ^ (m - j) * y ^ j) * y = x ^ (m + 1 - (j + 1)) * y ^ (j + 1) := by
          rw [hdeg, pow_succ]
          ring
        rw [hy_eq]
        exact hmon (j + 1) (by omega)
    rw [← Submodule.colon_span] at hcol
    exact Submodule.mul_le.mpr fun u hu v hv ↦ Submodule.mem_colon.mp (hcol hu) v hv

private lemma two_ne_zero_of_ringChar_ne_two {k : Type*} [Field k] (hchar2 : ringChar k ≠ 2) :
    (2 : k) ≠ 0 := by
  intro h2
  have hdvd : ringChar k ∣ 2 := by
    have hnat : ((2 : ℕ) : k) = 0 := by simpa using h2
    exact ringChar.dvd hnat
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · exact hchar2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by decide)

/-- **Fermat-node telescoping identity.** Over a field $k$ with $\mathrm{char}\,k \ne 2$ and
$1 + (-2)^n \ne 0$ in $k$, let $f = X_0 X_1 (X_0^n + X_1^n) \in k\llbracket X_0, X_1 \rrbracket$
and $\mathfrak{m}$ be the image of the maximal ideal in
$R = k\llbracket X_0, X_1 \rrbracket / (f)$. Then
$\mathfrak{m}^{n+2} = (\bar{X}_0 + 2 \bar{X}_1) \mathfrak{m}^{n+1}$. -/
theorem maximalIdeal_pow_fermatHypersurface_eq {k : Type*} [Field k] {n : ℕ}
    (hchar2 : ringChar k ≠ 2) (h12 : (1 + (-2 : k) ^ n) ≠ 0) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ n + MvPowerSeries.X 1 ^ n)
    let π := Ideal.Quotient.mk (Ideal.span {f})
    (maximalIdeal (MvPowerSeries (Fin 2) k)).map π ^ (n + 2) =
      Ideal.span {π (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)} *
        (maximalIdeal (MvPowerSeries (Fin 2) k)).map π ^ (n + 1) := by
  dsimp only
  let S := MvPowerSeries (Fin 2) k
  let f : S :=
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ n + MvPowerSeries.X 1 ^ n)
  let R := S ⧸ Ideal.span {f}
  let π : S →+* R := Ideal.Quotient.mk (Ideal.span {f})
  let φ : k →+* R := π.comp MvPowerSeries.C
  let x : R := π (MvPowerSeries.X 0)
  let y : R := π (MvPowerSeries.X 1)
  let I : Ideal R := (maximalIdeal S).map π
  let w : R := π (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)
  let J : Ideal R := Ideal.span {w} * I ^ (n + 1)
  change I ^ (n + 2) = J
  have hw_eq : w = x + 2 * y := by
    dsimp only [w, x, y]
    rw [map_add, map_mul, map_ofNat, map_ofNat]
  have hI_span : I = Ideal.span {x, y} := by
    dsimp only [I, x, y]
    rw [maximalIdeal_fin_two_eq_span_pair, Ideal.map_span, Set.image_insert_eq,
      Set.image_singleton]
  have hx_I : x ∈ I := hI_span ▸ Ideal.subset_span (Set.mem_insert x {y})
  have hy_I : y ∈ I := hI_span ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl)
  have hw_I : w ∈ I := hw_eq ▸ I.add_mem hx_I (I.mul_mem_left 2 hy_I)
  refine le_antisymm ?_ ?_
  · rw [hI_span]
    have hrel_zero : x ^ (n + 1) * y + x * y ^ (n + 1) = 0 := by
      have hπf : π f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
      have hexp : π f = x ^ (n + 1) * y + x * y ^ (n + 1) := by
        dsimp only [f, x, y]
        simp only [map_mul, map_add, map_pow]
        ring
      exact hexp.symm.trans hπf
    have hrel : x * y ^ (n + 1) = -(x ^ (n + 1) * y) := eq_neg_of_add_eq_zero_right hrel_zero
    let z : ℕ → R := fun i ↦ x ^ (n + 2 - i) * y ^ i + 2 * (x ^ (n + 1 - i) * y ^ (i + 1))
    have hz_mem : ∀ i ≤ n + 1, z i ∈ J := fun i hi ↦ by
      have hdeg1 : n + 2 - i = (n + 1 - i) + 1 := by omega
      have hzi_eq : z i = w * (x ^ (n + 1 - i) * y ^ i) := by
        dsimp only [z]
        rw [hw_eq, hdeg1, pow_succ, pow_succ]
        ring
      have hmon_I : x ^ (n + 1 - i) * y ^ i ∈ I ^ (n + 1) := by
        have hpow_eq : I ^ ((n + 1 - i) + i) = I ^ (n + 1) :=
          congrArg (I ^ ·) (by omega)
        rw [← hpow_eq, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx_I _) (Ideal.pow_mem_pow hy_I _)
      rw [hzi_eq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self w) hmon_I
    have h2_ne : (2 : k) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar2
    have hφ2 : φ (2 : k)⁻¹ * (2 : R) = 1 := by
      have h := congrArg φ (inv_mul_cancel₀ h2_ne)
      rwa [map_mul, map_ofNat φ 2, map_one] at h
    have hxny : x ^ (n + 1) * y ∈ J := by
      by_cases hn0 : n = 0
      · subst hn0
        simp only [zero_add, pow_one] at hrel_zero ⊢
        have h2xy : (2 : R) * (x * y) = 0 := by linear_combination hrel_zero
        have hxy0 : x * y = 0 := by
          calc x * y = (φ (2 : k)⁻¹ * (2 : R)) * (x * y) := by rw [hφ2, one_mul]
            _ = φ (2 : k)⁻¹ * ((2 : R) * (x * y)) := by ring
            _ = 0 := by rw [h2xy, mul_zero]
        rw [hxy0]
        exact J.zero_mem
      · have hn1 : 1 ≤ n := by omega
        have htel : ∀ m, 1 ≤ m → m ≤ n →
            ∑ i ∈ Finset.Icc 1 m, (-2 : R) ^ (i - 1) * z i =
              x ^ (n + 1) * y - (-2 : R) ^ m * (x ^ (n + 1 - m) * y ^ (m + 1)) := by
          intro m hm1 hmn
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm0 : m = 0
            · subst hm0
              simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero,
                one_mul, pow_one]
              dsimp only [z]
              have hd1 : n + 2 - 1 = n + 1 := by omega
              have hd2 : n + 1 - 1 = n := by omega
              rw [hd1, hd2]
              ring
            · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega) (by omega)]
              dsimp only [z]
              have hd1 : m + 1 - 1 = m := by omega
              have hd2 : n + 2 - (m + 1) = n + 1 - m := by omega
              rw [hd1, hd2, pow_succ (-2 : R) m]
              ring
        have hsum_eq : ∑ i ∈ Finset.Icc 1 n, (-2 : R) ^ (i - 1) * z i =
            (1 + (-2 : R) ^ n) * (x ^ (n + 1) * y) := by
          rw [htel n hn1 le_rfl]
          have hdn : n + 1 - n = 1 := by omega
          rw [hdn, pow_one, hrel]
          ring
        have hsum_mem : ∑ i ∈ Finset.Icc 1 n, (-2 : R) ^ (i - 1) * z i ∈ J :=
          J.sum_mem fun i hi ↦
            J.mul_mem_left _ (hz_mem i (by have := (Finset.mem_Icc.mp hi).2; omega))
        rw [hsum_eq] at hsum_mem
        have hφ_unit : φ (1 + (-2 : k) ^ n)⁻¹ * (1 + (-2 : R) ^ n) = 1 := by
          have h := congrArg φ (inv_mul_cancel₀ h12)
          have hcast : φ (1 + (-2 : k) ^ n) = 1 + (-2 : R) ^ n := by
            rw [map_add, map_one, map_pow, map_neg, map_ofNat]
          rwa [map_mul, hcast, map_one] at h
        have hmul_mem := J.mul_mem_left (φ (1 + (-2 : k) ^ n)⁻¹) hsum_mem
        rwa [← mul_assoc, hφ_unit, one_mul] at hmul_mem
    have hup : ∀ idx ≤ n + 1, x ^ (n + 1 - idx) * y ^ (idx + 1) ∈ J := by
      intro idx hidx
      induction idx with
      | zero => simpa using hxny
      | succ idx ih =>
        have hzk : z (idx + 1) ∈ J := hz_mem (idx + 1) hidx
        have hd1 : n + 2 - (idx + 1) = n + 1 - idx := by omega
        have h2next : (2 : R) * (x ^ (n + 1 - (idx + 1)) * y ^ (idx + 2)) =
            z (idx + 1) - x ^ (n + 1 - idx) * y ^ (idx + 1) := by
          dsimp only [z]
          rw [hd1]
          ring
        have h2mem : (2 : R) * (x ^ (n + 1 - (idx + 1)) * y ^ (idx + 2)) ∈ J :=
          h2next ▸ J.sub_mem hzk (ih (by omega))
        have hcancel := J.mul_mem_left (φ (2 : k)⁻¹) h2mem
        rwa [← mul_assoc, hφ2, one_mul] at hcancel
    refine span_pair_pow_le_of_monomial_mem x y fun j hj ↦ ?_
    cases j with
    | zero =>
      have hz0 : z 0 ∈ J := hz_mem 0 (by omega)
      have hx_top : x ^ (n + 2) * y ^ 0 = z 0 - 2 * (x ^ (n + 1) * y) := by
        dsimp only [z]
        simp only [tsub_zero, pow_zero, mul_one, zero_add, pow_one]
        ring
      rw [tsub_zero, hx_top]
      exact J.sub_mem hz0 (J.mul_mem_left 2 hxny)
    | succ idx =>
      have hd : n + 2 - (idx + 1) = n + 1 - idx := by omega
      rw [hd]
      exact hup idx (by omega)
  · calc J = Ideal.span {w} * I ^ (n + 1) := rfl
      _ ≤ I * I ^ (n + 1) :=
          Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hw_I)
      _ = I ^ (n + 2) := (pow_succ' I (n + 1)).symm

/-- Principal-containment consequence of `maximalIdeal_pow_fermatHypersurface_eq`: under
$\mathrm{char}\,k \ne 2$ and $1 + (-2)^n \ne 0$ in $k$, $\mathfrak{m}^{n+2} \subseteq
(\bar{X}_0 + 2 \bar{X}_1)$ in $k\llbracket X_0, X_1 \rrbracket / (X_0 X_1 (X_0^n + X_1^n))$. -/
theorem maximalIdeal_pow_fermatHypersurface_le_span {k : Type*} [Field k] {n : ℕ}
    (hchar2 : ringChar k ≠ 2) (h12 : (1 + (-2 : k) ^ n) ≠ 0) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ n + MvPowerSeries.X 1 ^ n)
    let π := Ideal.Quotient.mk (Ideal.span {f})
    (maximalIdeal (MvPowerSeries (Fin 2) k)).map π ^ (n + 2) ≤
      Ideal.span {π (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)} := by
  dsimp only
  rw [maximalIdeal_pow_fermatHypersurface_eq hchar2 h12]
  exact Submodule.mul_le.mpr fun u hu v _ ↦ Ideal.mul_mem_right v _ hu

/-- Arithmetic helper in positive odd characteristic: for any field $k$ of characteristic $p > 2$
and any $n \in \mathbb{N}$, $\mathrm{char}\,k \ne 2$ and $1 + (-2)^{p^n} \ne 0$ in $k$. -/
theorem ringChar_ne_two_and_one_add_neg_two_pow_prime_pow_ne_zero {k : Type*} [Field k]
    {p : ℕ} [CharP k p] (hp : 2 < p) (n : ℕ) :
    ringChar k ≠ 2 ∧ (1 + (-2 : k) ^ (p ^ n)) ≠ 0 := by
  have hp_prime : p.Prime :=
    (CharP.char_is_prime_or_zero k p).resolve_right (by omega)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hchar_eq : ringChar k = p := ringChar.eq k p
  refine ⟨by omega, ?_⟩
  have hp_odd : Odd (p ^ n) := (hp_prime.odd_of_ne_two (by omega)).pow
  have h2_pow : (2 : k) ^ (p ^ n) = 2 := by
    have hfrob := add_pow_char_pow_of_commute p n (Commute.all (1 : k) 1)
    norm_num at hfrob
    exact hfrob
  have hneg2 : (-2 : k) ^ (p ^ n) = -2 := by
    rw [show (-2 : k) = -(2 : k) by ring, hp_odd.neg_pow, h2_pow]
  have hval : (1 + (-2 : k) ^ (p ^ n)) = -1 := by
    rw [hneg2]
    ring
  rw [hval]
  exact neg_ne_zero.mpr one_ne_zero

/-- Specialization of `maximalIdeal_pow_fermatHypersurface_eq` to fields $k$ of characteristic
$p > 2$ at exponent $p^n$ ($n \ge 0$):
$\mathfrak{m}^{p^n + 2} = (\bar{X}_0 + 2 \bar{X}_1) \mathfrak{m}^{p^n + 1}$. -/
theorem maximalIdeal_pow_fermatHypersurface_charP_eq {k : Type*} [Field k]
    {p : ℕ} [CharP k p] (hp : 2 < p) (n : ℕ) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (MvPowerSeries.X 0 ^ (p ^ n) + MvPowerSeries.X 1 ^ (p ^ n))
    let π := Ideal.Quotient.mk (Ideal.span {f})
    (maximalIdeal (MvPowerSeries (Fin 2) k)).map π ^ (p ^ n + 2) =
      Ideal.span {π (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)} *
        (maximalIdeal (MvPowerSeries (Fin 2) k)).map π ^ (p ^ n + 1) := by
  obtain ⟨hchar2, h12⟩ := ringChar_ne_two_and_one_add_neg_two_pow_prime_pow_ne_zero (k := k) hp n
  exact maximalIdeal_pow_fermatHypersurface_eq hchar2 h12

end FermatTelescoping

end Papers.arxiv_2308_14932
