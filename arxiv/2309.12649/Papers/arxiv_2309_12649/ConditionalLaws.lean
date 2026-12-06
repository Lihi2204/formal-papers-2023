module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import Papers.arxiv_2309_12649.NaturalExtension

/-!
# Extended Digits, Extended States, and Generalized Brodén–Borel–Lévy Conditional Laws

Doubly infinite incomplete quotients and extended Markov states on the natural extension
$(I \times I, \overline{\rho}_N)$, together with the two-sided and one-sided conditional
expectation laws underlying the generalized Brodén–Borel–Lévy theory for Rényi-type maps:

1. **Extended incomplete quotients and extended states** (`renyiExtDigit`, `renyiExtState`,
   `renyiExtPastSigma`, `renyiExtFutureSigma`): coordinate formulas for $\overline{a}_n$,
   $\overline{a}_0$, $\overline{a}_{-n}$, strict stationarity on $\mathbb{Z}$ and $\mathbb{N}$,
   extended state identity $\overline{s}_l = \overline{s}_0 \circ (\overline{R}_N)^l$ with
   marginal law $\rho_N$, conditional distribution of $[0, x] \times I$ given
   $\sigma(\overline{a}_0, \overline{a}_{-1}, \ldots)$, and one-step transition laws
   $P_{N, i}(\overline{s}_l)$.
2. **One-sided state Markov chain and generalized Brodén–Borel–Lévy laws**: transition conditional
   probabilities and pushforward step law of $(s^t_{N, n})_{n \in \mathbb{N}}$ under $\rho^t_N$,
   conditional distribution $\rho^t_N(R_N^n < x \mid a_1, \ldots, a_n)$, and conditional
   expectation $\rho^t_N(A \mid a_1, \ldots, a_n) = \rho^{s^t_{N, n}}_N(R_N^n(A))$ for events in
   $\mathcal{B}^\infty_{n+1}$.

## Main declarations

- `Papers.arxiv_2309_12649.renyiExtDigit`, `Papers.arxiv_2309_12649.renyiExtState`,
  `Papers.arxiv_2309_12649.renyiExtPastSigma`, `Papers.arxiv_2309_12649.renyiExtFutureSigma`,
  `Papers.arxiv_2309_12649.isStationaryProcess_renyiExtDigit`,
  `Papers.arxiv_2309_12649.condExp_Iic_prod_univ_renyiExtPastSigma_zero`,
  `Papers.arxiv_2309_12649.condExp_renyiExtDigit_one_eq_renyiExtPastSigma_zero`,
  `Papers.arxiv_2309_12649.condExp_renyiExtDigit_add_one_eq_renyiExtPastSigma`
- `Papers.arxiv_2309_12649.condExp_renyiDigit_succ_eq_renyiPastSigma`,
  `Papers.arxiv_2309_12649.condExp_renyiDigit_succ_eq_comap_renyiState`,
  `Papers.arxiv_2309_12649.renyiCondMeasure_real_preimage_renyiState_succ`,
  `Papers.arxiv_2309_12649.condExp_preimage_iterate_renyiMap_Iio`,
  `Papers.arxiv_2309_12649.condExp_renyiFutureSigma_succ`,
  `Papers.arxiv_2309_12649.renyiCondMeasure_real_inter_renyiCylinder_div`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 2.2, lines 227–249: `renyiExtDigit`, `renyiExtDigit_natCast`, `renyiExtDigit_zero`,
  `renyiExtDigit_neg_natCast`, `renyiExtDigit_add_ae`, `map_renyiExtDigit_add_eq`,
  `measurePreserving_shift_renyiExtDigit`, `isStationaryProcess_renyiExtDigit`.
- Section 2.2, `Theorem 2.1` (`(2.8)`), `Corollary 2.2` (`(2.9)`),
  `Remark 2.3` (`(2.10)`), and eq. `(2.11)` (lines 252–306): `renyiExtState`,
  `renyiExtPastSigma`, `renyiExtState_zero_of_ne_one`, `renyiExtState_eq_comp_renyiNatExtZPow`,
  `renyiExtMeasure_real_renyiExtState_lt_eq_univ_prod`, `renyiExtMeasure_real_renyiExtState_lt`,
  `condExp_Iic_prod_univ_renyiExtPastSigma_zero`,
  `condExp_renyiExtDigit_one_eq_renyiExtPastSigma_zero`,
  `condExp_renyiExtDigit_add_one_eq_renyiExtPastSigma`.
- Section 2.2, `Remark 2.4`, `Theorem 2.5` (`(2.15)`), and `Corollary 2.6` (`(2.18)`)
  (lines 333–403):
  `condExp_renyiDigit_succ_eq_renyiPastSigma`, `condExp_renyiDigit_succ_eq_comap_renyiState`,
  `condExp_renyiState_succ_eq_renyiPastSigma`, `condExp_renyiState_succ_eq_comap_renyiState`,
  `renyiCondMeasure_real_preimage_renyiState_succ`, `condExp_preimage_iterate_renyiMap_Iio`,
  `measurableSet_image_iterate_renyiMap`, `condExp_renyiFutureSigma_succ`,
  `renyiCondMeasure_real_inter_renyiCylinder_div`.
- Section 4, lines 1120–1125: `renyiExtFutureSigma`, `renyiExtFutureSigma_natCast_eq_comap`,
  `measurableSet_renyiExtFutureSigma_natCast_iff`,
  `exists_ae_eq_univ_prod_of_measurableSet_renyiExtPastSigma_zero`,
  `preimage_renyiExtState_zero_ae_eq_univ_prod`.

## Formalization Notes

In `arXiv:2309.12649v1`, Section 2.2 (lines 239–244), the pointwise identities
$\overline{a}_0(x, y) = a_1(y)$ and $\overline{a}_{-n}(x, y) = a_{n+1}(y)$ are written for all
$(x, y) \in I^2$. Because $\overline{R}_N(1, y) = (0, 1)$ collapses $\{1\} \times I$, at $(1, 0)$
one has $\overline{a}_0(1, 0) = a_1(u_{N, N}(1)) = N + 1 \neq N = a_1(0)$. Restricting to the
$\overline{\rho}_N$-conull square $[0, 1)^2 = \{p \in I \times I \mid p_1 \neq 1 \wedge
p_2 \neq 1\}$ restores exact coordinate identities (`renyiExtDigit_zero`,
`renyiExtDigit_neg_natCast`) and $\overline{\rho}_N$-almost everywhere validity on $I^2$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2309_12649

private lemma ne_one_of_coe_lt_one {x : I} (h : (x : ℝ) < 1) : x ≠ 1 :=
  fun hx ↦ by rw [hx] at h; exact lt_irrefl (1 : ℝ) h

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

private lemma measurable_renyiCondMeasure_real_apply (N : ℕ) {B : Set I} (hB : MeasurableSet B) :
    Measurable fun t : I ↦ (renyiCondMeasure N t).real B :=
  ENNReal.measurable_toReal.comp (measurable_renyiCondMeasure_apply N hB)

/-! ### 1. Extended Incomplete Quotients, Extended States, and Two-Sided Conditional Laws -/

/-- Extended incomplete quotient $\overline{a}_l(p) = a_1(((\overline{R}_N)^{l-1}(p))_1)$ for
$l \in \mathbb{Z}$. -/
@[nolint defsWithUnderscore]
def renyiExtDigit (N : ℕ) (l : ℤ) (p : I × I) : ℕ∞ :=
  renyiDigit₁ N (renyiNatExtZPow N (l - 1) p).1
theorem renyiExtDigit_def (N : ℕ) (l : ℤ) (p : I × I) :
    renyiExtDigit N l p = renyiDigit₁ N (renyiNatExtZPow N (l - 1) p).1 := by rfl
@[simp, grind =] theorem renyiExtDigit_one (N : ℕ) (p : I × I) :
    renyiExtDigit N 1 p = renyiDigit₁ N p.1 := by rw [renyiExtDigit_def]; simp
/-- `renyiExtDigit N l` is Borel measurable on $I \times I$ for every $l \in \mathbb{Z}$. -/
@[fun_prop] theorem measurable_renyiExtDigit (N : ℕ) (l : ℤ) :
    Measurable (renyiExtDigit N l) := by
  have h : renyiExtDigit N l = fun p : I × I ↦
      renyiDigit₁ N (renyiNatExtZPow N (l - 1) p).1 := funext (renyiExtDigit_def N l)
  rw [h]
  exact (measurable_renyiDigit₁ N).comp (measurable_fst.comp (measurable_renyiNatExtZPow N (l - 1)))
/-- Positive-index formula $\overline{a}_n(x, y) = a_n(x)$ for all $1 \le n$ and $p \in I^2$. -/
theorem renyiExtDigit_natCast (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : I × I) :
    renyiExtDigit N (n : ℤ) p = renyiDigit N n p.1 := by
  have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [renyiExtDigit_def, hsub, renyiNatExtZPow_natCast, fst_iterate_renyiNatExt, renyiDigit_def]
/-- Zero-index formula $\overline{a}_0(x, y) = a_1(y)$ for $1 \le N$ and $p_1 \neq 1$. -/
theorem renyiExtDigit_zero {N : ℕ} (hN : 1 ≤ N) {p : I × I} (hp₁ : p.1 ≠ 1) :
    renyiExtDigit N 0 p = renyiDigit₁ N p.2 := by
  rw [renyiExtDigit_def, zero_sub, renyiNatExtZPow_neg_one, fst_renyiNatExtInv]
  by_cases hp₂ : p.2 = 1
  · rw [hp₂, renyiDigit₁_one, renyiExtBranch_top, renyiDigit₁_one]
  · rw [← renyiDigit_one_eq N p.2, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp₂),
      renyiExtBranch_coe, renyiDigit₁_renyiBranch hN (le_renyiNatDigit hN (Or.inl hp₂)) hp₁]
/-- Nonpositive-index formula $\overline{a}_{-n}(x, y) = a_{n+1}(y)$ for $1 \le N$, $n \in
\mathbb{N}$, and $p_1 \neq 1$, $p_2 \neq 1$. -/
theorem renyiExtDigit_neg_natCast {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiExtDigit N (-(n : ℤ)) p = renyiDigit N (n + 1) p.2 := by
  have hsub : -(n : ℤ) - 1 = Int.negSucc n := by omega
  rw [renyiExtDigit_def, hsub, renyiNatExtZPow_negSucc,
    iterate_renyiNatExtInv_of_ne_one N (n + 1) hp₂, renyiWordState_succ_init]
  have hz : renyiWordState N p.1
      (Fin.init (fun k : Fin (n + 1) ↦ renyiNatDigit N (k.1 + 1) p.2)) ≠ 1 := by
    rcases n with _ | m
    · simp [hp₁]
    · rw [renyiWordState_succ_init]
      exact renyiBranch_ne_one hN (le_renyiNatDigit hN (Or.inl hp₂)) _
  change renyiDigit₁ N (renyiBranch N (renyiNatDigit N (n + 1) p.2) _) = _
  rw [renyiDigit₁_renyiBranch hN (le_renyiNatDigit hN (Or.inl hp₂)) hz,
    renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp₂)]
/-- Almost everywhere positive-index identity $\overline{a}_n =_{\mathrm{a.e.}} a_n \circ
\mathrm{fst}$ under `renyiExtMeasure N` for $1 \le n$. -/
theorem renyiExtDigit_natCast_ae (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    renyiExtDigit N (n : ℤ) =ᵐ[renyiExtMeasure N] fun p ↦ renyiDigit N n p.1 :=
  Eventually.of_forall (renyiExtDigit_natCast N hn)
/-- Almost everywhere zero-index identity $\overline{a}_0 =_{\mathrm{a.e.}} a_1 \circ \mathrm{snd}$
under `renyiExtMeasure N` for $1 \le N$. -/
theorem renyiExtDigit_zero_ae {N : ℕ} (hN : 1 ≤ N) :
    renyiExtDigit N 0 =ᵐ[renyiExtMeasure N] fun p ↦ renyiDigit₁ N p.2 :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦ renyiExtDigit_zero hN hp.1
/-- Almost everywhere nonpositive-index identity $\overline{a}_{-n} =_{\mathrm{a.e.}}
a_{n+1} \circ \mathrm{snd}$ under `renyiExtMeasure N` for $1 \le N$. -/
theorem renyiExtDigit_neg_natCast_ae {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    renyiExtDigit N (-(n : ℤ)) =ᵐ[renyiExtMeasure N] fun p ↦ renyiDigit N (n + 1) p.2 :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiExtDigit_neg_natCast hN n hp.1 hp.2
/-- Shift equivariance $\overline{a}_{l+m}(p) = \overline{a}_l((\overline{R}_N)^m(p))$ on
$[0, 1) \times [0, 1)$ for $1 \le N$. -/
theorem renyiExtDigit_add {N : ℕ} (hN : 1 ≤ N) (l m : ℤ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiExtDigit N (l + m) p = renyiExtDigit N l (renyiNatExtZPow N m p) := by
  rw [renyiExtDigit_def, renyiExtDigit_def, show l + m - 1 = (l - 1) + m by ring,
    renyiNatExtZPow_add hN (l - 1) m hp₁ hp₂]
/-- Almost everywhere shift equivariance $\overline{a}_{l+m} =_{\mathrm{a.e.}} \overline{a}_l
\circ (\overline{R}_N)^m$ under `renyiExtMeasure N` for $1 \le N$. -/
theorem renyiExtDigit_add_ae {N : ℕ} (hN : 1 ≤ N) (l m : ℤ) :
    renyiExtDigit N (l + m) =ᵐ[renyiExtMeasure N] renyiExtDigit N l ∘ renyiNatExtZPow N m :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiExtDigit_add hN l m hp.1 hp.2
/-- Joint-law shift invariance of $(\overline{a}_l)_{l \in \mathbb{Z}}$ under `renyiExtMeasure N`
for $2 \le N$ and any index family `idx : ι → ℤ`. -/
theorem map_renyiExtDigit_add_eq {N : ℕ} (hN : 2 ≤ N) {ι : Type*} (idx : ι → ℤ) (m : ℤ) :
    (renyiExtMeasure N).map (fun p i ↦ renyiExtDigit N (idx i + m) p) =
      (renyiExtMeasure N).map (fun p i ↦ renyiExtDigit N (idx i) p) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hae : (fun p : I × I ↦ fun i : ι ↦ renyiExtDigit N (idx i + m) p) =ᵐ[renyiExtMeasure N]
      (fun p : I × I ↦ fun i : ι ↦ renyiExtDigit N (idx i) p) ∘ renyiNatExtZPow N m := by
    filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with p hp
    ext i; exact renyiExtDigit_add hN1 (idx i) m hp.1 hp.2
  have hmeas : Measurable (fun p : I × I ↦ fun i : ι ↦ renyiExtDigit N (idx i) p) :=
    measurable_pi_iff.2 fun i ↦ measurable_renyiExtDigit N (idx i)
  rw [Measure.map_congr hae, ← Measure.map_map hmeas (measurable_renyiNatExtZPow N m),
    (measurePreserving_renyiNatExtZPow hN m).map_eq]
/-- Two-sided shift invariance of the doubly infinite trajectory law of `renyiExtDigit N` on
$\mathbb{Z} \to \mathbb{N}_\infty$ for $2 \le N$. -/
theorem measurePreserving_shift_renyiExtDigit {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    MeasurePreserving (fun (x : ℤ → ℕ∞) (l : ℤ) ↦ x (l + m))
      ((renyiExtMeasure N).map (fun p (l : ℤ) ↦ renyiExtDigit N l p))
      ((renyiExtMeasure N).map (fun p (l : ℤ) ↦ renyiExtDigit N l p)) := by
  have hsh : Measurable (fun (x : ℤ → ℕ∞) (l : ℤ) ↦ x (l + m)) :=
    measurable_pi_iff.2 fun l ↦ measurable_pi_apply (l + m)
  have hpath : Measurable (fun p : I × I ↦ fun l : ℤ ↦ renyiExtDigit N l p) :=
    measurable_pi_iff.2 fun l ↦ measurable_renyiExtDigit N l
  refine ⟨hsh, ?_⟩
  rw [Measure.map_map hsh hpath]
  exact map_renyiExtDigit_add_eq hN id m
/-- Strict stationarity of `fun n : ℕ ↦ renyiExtDigit N (l + n)` under `renyiExtMeasure N` for
$2 \le N$ and any base index $l \in \mathbb{Z}$. -/
theorem isStationaryProcess_renyiExtDigit_shift {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    ProbabilityTheory.IsStationaryProcess
      (fun n : ℕ ↦ renyiExtDigit N (l + (n : ℤ))) (renyiExtMeasure N) :=
  (ProbabilityTheory.isStationaryProcess_orbit (measurePreserving_renyiNatExt hN)
    (measurable_renyiExtDigit N l)).congr_ae fun n ↦
      ((renyiExtDigit_add_ae (Nat.one_le_of_lt hN) l (n : ℤ)).trans
        (Eventually.of_forall fun p ↦ by simp)).symm
/-- Strict stationarity of `fun n : ℕ ↦ renyiExtDigit N n` under `renyiExtMeasure N` for
$2 \le N$. -/
theorem isStationaryProcess_renyiExtDigit {N : ℕ} (hN : 2 ≤ N) :
    ProbabilityTheory.IsStationaryProcess
      (fun n : ℕ ↦ renyiExtDigit N (n : ℤ)) (renyiExtMeasure N) := by
  simpa using isStationaryProcess_renyiExtDigit_shift hN 0
/-- Extended state $\overline{s}_l(p) = [\overline{a}_l(p), \overline{a}_{l-1}(p), \ldots]_R \in I$
for $l \in \mathbb{Z}$. -/
@[nolint defsWithUnderscore]
def renyiExtState (N : ℕ) (l : ℤ) (p : I × I) : I :=
  renyiContFractEval N (fun k : ℕ ↦ max N ((renyiExtDigit N (l - (k : ℤ)) p).toNat))
theorem renyiExtState_def (N : ℕ) (l : ℤ) (p : I × I) :
    renyiExtState N l p =
      renyiContFractEval N (fun k : ℕ ↦ max N ((renyiExtDigit N (l - (k : ℤ)) p).toNat)) := by rfl
/-- `renyiExtState N l` is Borel measurable on $I \times I$ for every $l \in \mathbb{Z}$. -/
@[fun_prop] theorem measurable_renyiExtState (N : ℕ) (l : ℤ) :
    Measurable (renyiExtState N l) := by
  have h : renyiExtState N l = fun p : I × I ↦
      renyiContFractEval N (fun k : ℕ ↦ max N ((renyiExtDigit N (l - (k : ℤ)) p).toNat)) :=
    funext (renyiExtState_def N l)
  rw [h]
  exact (measurable_renyiContFractEval_max N).comp (measurable_pi_iff.2 fun k ↦
    (measurable_of_countable ENat.toNat).comp (measurable_renyiExtDigit N (l - (k : ℤ))))
/-- For $2 \le N$, `renyiExtState N l` takes values strictly in $[0, 1)$. -/
theorem coe_renyiExtState_lt_one {N : ℕ} (hN : 2 ≤ N) (l : ℤ) (p : I × I) :
    (renyiExtState N l p : ℝ) < 1 :=
  coe_renyiContFractEval_lt_one hN fun _ ↦ le_max_left N _
theorem renyiExtState_ne_one {N : ℕ} (hN : 2 ≤ N) (l : ℤ) (p : I × I) :
    renyiExtState N l p ≠ 1 := ne_one_of_coe_lt_one (coe_renyiExtState_lt_one hN l p)
/-- On $[0, 1) \times [0, 1)$ and for $2 \le N$, $\overline{s}_0(x, y) = y$. -/
theorem renyiExtState_zero_of_ne_one {N : ℕ} (hN : 2 ≤ N) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) : renyiExtState N 0 p = p.2 := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hseq : (fun k : ℕ ↦ max N ((renyiExtDigit N ((0 : ℤ) - (k : ℤ)) p).toNat)) =
      fun k : ℕ ↦ renyiNatDigit N (k + 1) p.2 := funext fun k ↦ by
    rw [zero_sub, renyiExtDigit_neg_natCast hN1 k hp₁ hp₂,
      renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp₂), ENat.toNat_natCast,
      max_eq_right (le_renyiNatDigit hN1 (Or.inl hp₂))]
  rw [renyiExtState_def, hseq, renyiContFractEval_renyiNatDigit hN hp₂]
/-- Shift identity $\overline{s}_l(p) = \overline{s}_0((\overline{R}_N)^l(p))$ on $[0, 1) \times
[0, 1)$ for $1 \le N$. -/
theorem renyiExtState_eq_comp_renyiNatExtZPow {N : ℕ} (hN : 1 ≤ N) (l : ℤ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiExtState N l p = renyiExtState N 0 (renyiNatExtZPow N l p) := by
  simp only [renyiExtState_def, zero_sub]
  refine congr_arg (renyiContFractEval N) (funext fun k ↦ ?_)
  rw [show l - (k : ℤ) = -(k : ℤ) + l by ring, renyiExtDigit_add hN (-(k : ℤ)) l hp₁ hp₂]
/-- Second-coordinate formula $\overline{s}_l(p) = ((\overline{R}_N)^l(p))_2$ on $[0, 1) \times
[0, 1)$ for $2 \le N$. -/
theorem renyiExtState_eq_snd_renyiNatExtZPow {N : ℕ} (hN : 2 ≤ N) (l : ℤ) {p : I × I}
    (hp₁ : p.1 ≠ 1) (hp₂ : p.2 ≠ 1) :
    renyiExtState N l p = (renyiNatExtZPow N l p).2 := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  rw [renyiExtState_eq_comp_renyiNatExtZPow hN1 l hp₁ hp₂,
    renyiExtState_zero_of_ne_one hN (fst_renyiNatExtZPow_ne_one hN1 l hp₁ hp₂)
      (snd_renyiNatExtZPow_ne_one hN1 l hp₁ hp₂)]
/-- Almost everywhere identity $\overline{s}_0 =_{\mathrm{a.e.}} \mathrm{snd}$ under
`renyiExtMeasure N` for $2 \le N$. -/
theorem renyiExtState_zero_ae {N : ℕ} (hN : 2 ≤ N) :
    renyiExtState N 0 =ᵐ[renyiExtMeasure N] Prod.snd :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiExtState_zero_of_ne_one hN hp.1 hp.2
/-- Almost everywhere identity $\overline{s}_l =_{\mathrm{a.e.}} \mathrm{snd} \circ
(\overline{R}_N)^l$ under `renyiExtMeasure N` for $2 \le N$. -/
theorem renyiExtState_ae_eq_snd_renyiNatExtZPow {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    renyiExtState N l =ᵐ[renyiExtMeasure N] Prod.snd ∘ renyiNatExtZPow N l :=
  (ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N).mono fun _ hp ↦
    renyiExtState_eq_snd_renyiNatExtZPow hN l hp.1 hp.2
/-- Strict stationarity of the extended state process `fun n : ℕ ↦ renyiExtState N (l + n)` under
`renyiExtMeasure N` for $2 \le N$. -/
theorem isStationaryProcess_renyiExtState {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    ProbabilityTheory.IsStationaryProcess
      (fun n : ℕ ↦ renyiExtState N (l + (n : ℤ))) (renyiExtMeasure N) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  refine (ProbabilityTheory.isStationaryProcess_orbit (measurePreserving_renyiNatExt hN)
    (measurable_renyiExtState N l)).congr_ae fun n ↦ ?_
  filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with p hp
  have hp_n1 : ((renyiNatExt N)^[n] p).1 ≠ 1 := by
    rw [← renyiNatExtZPow_natCast]; exact fst_renyiNatExtZPow_ne_one hN1 (n : ℤ) hp.1 hp.2
  have hp_n2 : ((renyiNatExt N)^[n] p).2 ≠ 1 := by
    rw [← renyiNatExtZPow_natCast]; exact snd_renyiNatExtZPow_ne_one hN1 (n : ℤ) hp.1 hp.2
  rw [renyiExtState_eq_snd_renyiNatExtZPow hN (l + (n : ℤ)) hp.1 hp.2,
    renyiNatExtZPow_add hN1 l (n : ℤ) hp.1 hp.2, renyiNatExtZPow_natCast,
    ← renyiExtState_eq_snd_renyiNatExtZPow hN l hp_n1 hp_n2]
/-- Sublevel distribution $\overline{\rho}_N(\overline{s}_l < x) = \overline{\rho}_N(I \times
[0, x))$ for $2 \le N$, $l \in \mathbb{Z}$, and $x \in I$. -/
theorem renyiExtMeasure_renyiExtState_lt {N : ℕ} (hN : 2 ≤ N) (l : ℤ) (x : I) :
    (renyiExtMeasure N) {p : I × I | renyiExtState N l p < x} =
      (renyiExtMeasure N) (Set.univ ×ˢ Set.Iio x) := by
  have hae : {p : I × I | renyiExtState N l p < x} =ᵐ[renyiExtMeasure N]
      renyiNatExtZPow N l ⁻¹' (Set.univ ×ˢ Set.Iio x) := by
    rw [eventuallyEqSet_iff]
    filter_upwards [renyiExtState_ae_eq_snd_renyiNatExtZPow hN l] with p hp
    simp [hp]
  rw [measure_congr hae, (measurePreserving_renyiNatExtZPow hN l).measure_preimage
    (MeasurableSet.univ.prod measurableSet_Iio).nullMeasurableSet]
/-- Real-valued sublevel identity $\overline{\rho}_N(\overline{s}_l < x) =
\overline{\rho}_N(I \times [0, x))$ for $2 \le N$, $l \in \mathbb{Z}$, and $x \in I$. -/
theorem renyiExtMeasure_real_renyiExtState_lt_eq_univ_prod {N : ℕ} (hN : 2 ≤ N) (l : ℤ) (x : I) :
    (renyiExtMeasure N).real {p : I × I | renyiExtState N l p < x} =
      (renyiExtMeasure N).real (Set.univ ×ˢ Set.Iio x) := by
  simp [measureReal_def, renyiExtMeasure_renyiExtState_lt hN l x]
/-- Sublevel marginal identity $\overline{\rho}_N(\overline{s}_l < x) = \rho_N([0, x))$ for
$2 \le N$, $l \in \mathbb{Z}$, and $x \in I$. -/
theorem renyiExtMeasure_real_renyiExtState_lt {N : ℕ} (hN : 2 ≤ N) (l : ℤ) (x : I) :
    (renyiExtMeasure N).real {p : I × I | renyiExtState N l p < x} =
      (renyiMeasure N).real (Set.Iio x) := by
  rw [renyiExtMeasure_real_renyiExtState_lt_eq_univ_prod hN l x,
    renyiExtMeasure_real_univ_prod hN measurableSet_Iio]
/-- Extended past $\sigma$-algebra $\sigma(\overline{a}_l, \overline{a}_{l-1}, \ldots)$ on
$I \times I$. -/
@[instance_reducible, nolint defsWithUnderscore]
def renyiExtPastSigma (N : ℕ) (l : ℤ) : MeasurableSpace (I × I) :=
  ⨆ k : ℕ, MeasurableSpace.comap (renyiExtDigit N (l - (k : ℤ))) inferInstance
theorem renyiExtPastSigma_def (N : ℕ) (l : ℤ) :
    renyiExtPastSigma N l =
      ⨆ k : ℕ, MeasurableSpace.comap (renyiExtDigit N (l - (k : ℤ))) inferInstance := by rfl
/-- Every set in `renyiExtPastSigma N l` is Borel measurable on $I \times I$. -/
theorem renyiExtPastSigma_le (N : ℕ) (l : ℤ) :
    renyiExtPastSigma N l ≤ (inferInstance : MeasurableSpace (I × I)) := by
  rw [renyiExtPastSigma_def]
  exact iSup_le fun k ↦ (measurable_renyiExtDigit N (l - (k : ℤ))).comap_le
/-- Monotonicity of `l ↦ renyiExtPastSigma N l` on $\mathbb{Z}$. -/
theorem renyiExtPastSigma_mono (N : ℕ) : Monotone (renyiExtPastSigma N) := fun l₁ l₂ hl ↦ by
  rw [renyiExtPastSigma_def, renyiExtPastSigma_def]
  exact iSup_le fun k ↦ by
    have heq : l₁ - (k : ℤ) = l₂ - (((l₂ - l₁).toNat + k : ℕ) : ℤ) := by omega
    rw [heq]; exact le_iSup_of_le ((l₂ - l₁).toNat + k) le_rfl
/-- `renyiExtState N l` is measurable with respect to `renyiExtPastSigma N l`. -/
theorem measurable_renyiExtState_renyiExtPastSigma (N : ℕ) (l : ℤ) :
    Measurable[renyiExtPastSigma N l] (renyiExtState N l) := by
  have hseq : Measurable[renyiExtPastSigma N l]
      (fun p : I × I ↦ fun k : ℕ ↦ (renyiExtDigit N (l - (k : ℤ)) p).toNat) :=
    (@measurable_pi_iff (I × I) ℕ (fun _ ↦ ℕ) (renyiExtPastSigma N l) _ _).2 fun k ↦
      (measurable_of_countable ENat.toNat).comp (mα := renyiExtPastSigma N l)
        (@Measurable.of_comap_le (I × I) ℕ∞ (renyiExtPastSigma N l) _
          (renyiExtDigit N (l - (k : ℤ))) (by
            rw [renyiExtPastSigma_def]
            exact le_iSup (fun r : ℕ ↦ MeasurableSpace.comap (renyiExtDigit N (l - (r : ℤ)))
              inferInstance) k))
  have h : renyiExtState N l = (fun d : ℕ → ℕ ↦ renyiContFractEval N (fun k ↦ max N (d k))) ∘
      (fun p : I × I ↦ fun k : ℕ ↦ (renyiExtDigit N (l - (k : ℤ)) p).toNat) :=
    funext (renyiExtState_def N l)
  rw [h]
  exact (measurable_renyiContFractEval_max N).comp (mα := renyiExtPastSigma N l) hseq
/-- Extended future $\sigma$-algebra $\sigma(\overline{a}_l, \overline{a}_{l+1}, \ldots)$ on
$I \times I$. -/
@[instance_reducible, nolint defsWithUnderscore]
def renyiExtFutureSigma (N : ℕ) (l : ℤ) : MeasurableSpace (I × I) :=
  ⨆ k : ℕ, MeasurableSpace.comap (renyiExtDigit N (l + (k : ℤ))) inferInstance
theorem renyiExtFutureSigma_def (N : ℕ) (l : ℤ) :
    renyiExtFutureSigma N l =
      ⨆ k : ℕ, MeasurableSpace.comap (renyiExtDigit N (l + (k : ℤ))) inferInstance := by rfl
/-- Every set in `renyiExtFutureSigma N l` is Borel measurable on $I \times I$. -/
theorem renyiExtFutureSigma_le (N : ℕ) (l : ℤ) :
    renyiExtFutureSigma N l ≤ (inferInstance : MeasurableSpace (I × I)) := by
  rw [renyiExtFutureSigma_def]
  exact iSup_le fun k ↦ (measurable_renyiExtDigit N (l + (k : ℤ))).comap_le
/-- For $1 \le n$, `renyiExtFutureSigma N n` equals the pullback of `renyiFutureSigma N n` along
`Prod.fst`. -/
theorem renyiExtFutureSigma_natCast_eq_comap (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    renyiExtFutureSigma N (n : ℤ) = MeasurableSpace.comap Prod.fst (renyiFutureSigma N n) := by
  have hshift : ∀ k : ℕ, renyiExtDigit N ((n : ℤ) + (k : ℤ)) =
      (renyiDigit N (n + k)) ∘ Prod.fst := fun k ↦ funext fun p ↦ by
    rw [show (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) by push_cast; rfl,
      renyiExtDigit_natCast N (by omega) p, Function.comp_apply]
  rw [renyiExtFutureSigma_def]; simp_rw [hshift, ← MeasurableSpace.comap_comp]
  rw [← MeasurableSpace.comap_iSup, ← renyiFutureSigma_def]
/-- Characterization of sets in `renyiExtFutureSigma N n` ($1 \le n$) as $A \times I$ with
$A \in \mathcal{B}^\infty_n$. -/
theorem measurableSet_renyiExtFutureSigma_natCast_iff (N : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (S : Set (I × I)) :
    @MeasurableSet (I × I) (renyiExtFutureSigma N (n : ℤ)) S ↔
      ∃ A : Set I, @MeasurableSet I (renyiFutureSigma N n) A ∧ S = A ×ˢ Set.univ := by
  rw [renyiExtFutureSigma_natCast_eq_comap N hn]
  constructor
  · rintro ⟨A, hA, rfl⟩; exact ⟨A, hA, by ext ⟨x, y⟩; simp⟩
  · rintro ⟨A, hA, rfl⟩; exact ⟨A, hA, by ext ⟨x, y⟩; simp⟩
private lemma exists_ae_eq_preimage_univ_prod_of_measurableSet_renyiExtPastSigma {N : ℕ}
    (hN : 1 ≤ N) (l : ℤ) {s : Set (I × I)} (hs : @MeasurableSet (I × I) (renyiExtPastSigma N l) s) :
    ∃ E : Set I, MeasurableSet E ∧
      s =ᵐ[renyiExtMeasure N] renyiNatExtZPow N l ⁻¹' (Set.univ ×ˢ E) := by
  let D : I × I → ℕ → ℕ∞ := fun p k ↦ renyiExtDigit N (l - (k : ℤ)) p
  have hcomap : renyiExtPastSigma N l = MeasurableSpace.comap D inferInstance := by
    rw [renyiExtPastSigma_def, show (inferInstance : MeasurableSpace (ℕ → ℕ∞)) =
      ⨆ k : ℕ, MeasurableSpace.comap (Function.eval k) inferInstance from rfl,
      MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]; rfl
  rw [hcomap] at hs; rcases hs with ⟨S, hS, rfl⟩
  refine ⟨(fun y : I ↦ fun k : ℕ ↦ renyiDigit N (k + 1) y) ⁻¹' S,
    (measurable_pi_iff.2 fun k ↦ measurable_renyiDigit N (k + 1)) hS, ?_⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with p hp
  have hseq : D p = fun k : ℕ ↦ renyiDigit N (k + 1) (renyiNatExtZPow N l p).2 := funext fun k ↦ by
    dsimp only [D]
    rw [show l - (k : ℤ) = -(k : ℤ) + l by ring, renyiExtDigit_add hN (-(k : ℤ)) l hp.1 hp.2,
      renyiExtDigit_neg_natCast hN k (fst_renyiNatExtZPow_ne_one hN l hp.1 hp.2)
        (snd_renyiNatExtZPow_ne_one hN l hp.1 hp.2)]
  simp [hseq]
/-- Every set in `renyiExtPastSigma N 0` agrees `renyiExtMeasure N`-a.e. with $I \times B$ for a
Borel set $B \subseteq I$ when $1 \le N$. -/
theorem exists_ae_eq_univ_prod_of_measurableSet_renyiExtPastSigma_zero {N : ℕ} (hN : 1 ≤ N)
    {s : Set (I × I)} (hs : @MeasurableSet (I × I) (renyiExtPastSigma N 0) s) :
    ∃ B : Set I, MeasurableSet B ∧ s =ᵐ[renyiExtMeasure N] Set.univ ×ˢ B := by
  obtain ⟨B, hB, h⟩ := exists_ae_eq_preimage_univ_prod_of_measurableSet_renyiExtPastSigma hN 0 hs
  refine ⟨B, hB, h.trans (Eventually.of_forall fun p ↦ ?_)⟩
  simp
/-- Conversely, for any Borel $B \subseteq I$ and $2 \le N$, `renyiExtState N 0 ⁻¹' B` belongs to
`renyiExtPastSigma N 0` and agrees `renyiExtMeasure N`-a.e. with $I \times B$. -/
theorem preimage_renyiExtState_zero_ae_eq_univ_prod {N : ℕ} (hN : 2 ≤ N) {B : Set I}
    (hB : MeasurableSet B) :
    @MeasurableSet (I × I) (renyiExtPastSigma N 0) (renyiExtState N 0 ⁻¹' B) ∧
      renyiExtState N 0 ⁻¹' B =ᵐ[renyiExtMeasure N] Set.univ ×ˢ B := by
  refine ⟨measurable_renyiExtState_renyiExtPastSigma N 0 hB, ?_⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [renyiExtState_zero_ae hN] with p hp
  simp [hp]
/-- Conditional expectation of `(renyiNatExtZPow N l) ⁻¹' (A ×ˢ Set.univ)` given
`renyiExtPastSigma N l` under `renyiExtMeasure N` ($2 \le N$). -/
theorem condExp_preimage_renyiNatExtZPow_prod_univ {N : ℕ} (hN : 2 ≤ N) (l : ℤ) {A : Set I}
    (hA : MeasurableSet A) :
    (renyiExtMeasure N)[(renyiNatExtZPow N l ⁻¹' (A ×ˢ Set.univ)).indicator (1 : I × I → ℝ) |
      renyiExtPastSigma N l] =ᵐ[renyiExtMeasure N]
      fun p ↦ (renyiCondMeasure N (renyiExtState N l p)).real A := by
  have := isProbabilityMeasure_renyiExtMeasure hN
  let f : I × I → ℝ := (renyiNatExtZPow N l ⁻¹' (A ×ˢ Set.univ)).indicator 1
  let g : I × I → ℝ := fun p ↦ (renyiCondMeasure N (renyiExtState N l p)).real A
  have hf_meas : MeasurableSet (renyiNatExtZPow N l ⁻¹' (A ×ˢ Set.univ)) :=
    (measurable_renyiNatExtZPow N l) (hA.prod MeasurableSet.univ)
  have hf_int : Integrable f (renyiExtMeasure N) := (integrable_const (1 : ℝ)).indicator hf_meas
  have hg_m : Measurable[renyiExtPastSigma N l] g :=
    (measurable_renyiCondMeasure_real_apply N hA).comp
      (measurable_renyiExtState_renyiExtPastSigma N l)
  have hg_int : Integrable g (renyiExtMeasure N) := by
    refine Integrable.of_bound ((hg_m.mono (renyiExtPastSigma_le N l) le_rfl).aestronglyMeasurable)
      1 (Eventually.of_forall fun p ↦ ?_)
    have := isProbabilityMeasure_renyiCondMeasure hN (renyiExtState N l p)
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq (renyiExtPastSigma_le N l) hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    (hg_m.stronglyMeasurable.aestronglyMeasurable)).symm
  obtain ⟨E, hE, hsE⟩ :=
    exists_ae_eq_preimage_univ_prod_of_measurableSet_renyiExtPastSigma (Nat.one_le_of_lt hN) l hs
  have hRHS : ∫ p in s, f p ∂(renyiExtMeasure N) =
      ∫ u in E, (renyiCondMeasure N u).real A ∂(renyiMeasure N) := by
    rw [setIntegral_congr_set hsE, setIntegral_indicator hf_meas]
    change ∫ _ in renyiNatExtZPow N l ⁻¹' (Set.univ ×ˢ E) ∩
      renyiNatExtZPow N l ⁻¹' (A ×ˢ Set.univ), (1 : ℝ) ∂renyiExtMeasure N = _
    rw [setIntegral_const, smul_eq_mul, mul_one, ← Set.preimage_inter,
      show (Set.univ ×ˢ E) ∩ (A ×ˢ Set.univ) = A ×ˢ E by ext ⟨u, v⟩; simp [and_comm],
      measureReal_def, (measurePreserving_renyiNatExtZPow hN l).measure_preimage
        (hA.prod hE).nullMeasurableSet, ← measureReal_def,
      renyiExtMeasure_real_prod_eq_integral_snd hN hA hE]
  have hmap : (renyiExtMeasure N).map (Prod.snd ∘ renyiNatExtZPow N l) = renyiMeasure N := by
    rw [← Measure.map_map measurable_snd (measurable_renyiNatExtZPow N l),
      (measurePreserving_renyiNatExtZPow hN l).map_eq, map_snd_renyiExtMeasure hN]
  have hg_ae : g =ᵐ[renyiExtMeasure N]
      (fun u : I ↦ (renyiCondMeasure N u).real A) ∘ (Prod.snd ∘ renyiNatExtZPow N l) := by
    filter_upwards [renyiExtState_ae_eq_snd_renyiNatExtZPow hN l] with p hp
    simp [g, hp]
  have hpre_eq : renyiNatExtZPow N l ⁻¹' (Set.univ ×ˢ E) =
      (Prod.snd ∘ renyiNatExtZPow N l) ⁻¹' E := by ext p; simp
  have hLHS : ∫ p in s, g p ∂(renyiExtMeasure N) =
      ∫ u in E, (renyiCondMeasure N u).real A ∂(renyiMeasure N) := by
    let φ : I → ℝ := fun u ↦ (renyiCondMeasure N u).real A
    have hφ_meas : AEStronglyMeasurable φ
        ((renyiExtMeasure N).map (Prod.snd ∘ renyiNatExtZPow N l)) :=
      (measurable_renyiCondMeasure_real_apply N hA).aestronglyMeasurable
    rw [setIntegral_congr_set hsE, setIntegral_congr_ae
      ((measurable_renyiNatExtZPow N l) (MeasurableSet.univ.prod hE))
      (hg_ae.mono fun _ hp _ ↦ hp), hpre_eq]
    change ∫ p in (Prod.snd ∘ renyiNatExtZPow N l) ⁻¹' E, φ ((Prod.snd ∘ renyiNatExtZPow N l) p)
      ∂(renyiExtMeasure N) = _
    rw [← setIntegral_map hE hφ_meas
      (measurable_snd.comp (measurable_renyiNatExtZPow N l)).aemeasurable, hmap]
  rw [hLHS, hRHS]
/-- Conditional expectation of $A \times I$ given `renyiExtPastSigma N 0` equals
$\rho^{\overline{s}_0}_N(A)$ almost everywhere under `renyiExtMeasure N` for $2 \le N$. -/
theorem condExp_prod_univ_renyiExtPastSigma_zero {N : ℕ} (hN : 2 ≤ N) {A : Set I}
    (hA : MeasurableSet A) :
    (renyiExtMeasure N)[(A ×ˢ Set.univ).indicator (1 : I × I → ℝ) | renyiExtPastSigma N 0]
      =ᵐ[renyiExtMeasure N] fun p ↦ (renyiCondMeasure N (renyiExtState N 0 p)).real A := by
  have h0 : renyiNatExtZPow N 0 ⁻¹' (A ×ˢ Set.univ) = A ×ˢ Set.univ := by ext p; simp
  simpa [h0] using condExp_preimage_renyiNatExtZPow_prod_univ hN 0 hA
/-- Conditional probability of $[0, x] \times I$ given $\sigma(\overline{a}_0, \overline{a}_{-1},
\ldots)$ equals $N x / (N - (1 - x)(1 - \overline{s}_0))$ almost everywhere under
`renyiExtMeasure N` for $2 \le N$. -/
theorem condExp_Iic_prod_univ_renyiExtPastSigma_zero {N : ℕ} (hN : 2 ≤ N) (x : I) :
    (renyiExtMeasure N)[(Set.Iic x ×ˢ Set.univ).indicator (1 : I × I → ℝ) |
      renyiExtPastSigma N 0] =ᵐ[renyiExtMeasure N]
      fun p ↦ (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (renyiExtState N 0 p : ℝ))) :=
  (condExp_prod_univ_renyiExtPastSigma_zero hN measurableSet_Iic).trans
    (Eventually.of_forall fun p ↦ renyiCondMeasure_real_Iic hN (renyiExtState N 0 p) x)
/-- Conditional probability of $\{\overline{a}_1 = i\}$ given $\sigma(\overline{a}_0,
\overline{a}_{-1}, \ldots)$ equals $P_{N, i}(\overline{s}_0)$ almost everywhere under
`renyiExtMeasure N` for $2 \le N \le i$. -/
theorem condExp_renyiExtDigit_one_eq_renyiExtPastSigma_zero {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) :
    (renyiExtMeasure N)[{p : I × I | renyiExtDigit N 1 p = (i : ℕ∞)}.indicator (1 : I × I → ℝ) |
      renyiExtPastSigma N 0] =ᵐ[renyiExtMeasure N]
      fun p ↦ renyiTransProb N i (renyiExtState N 0 p : ℝ) := by
  have hset : {p : I × I | renyiExtDigit N 1 p = (i : ℕ∞)} =
      renyiCylinder N ![i] ×ˢ Set.univ := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, renyiExtDigit_one, Set.mem_prod, mem_renyiCylinder_iff,
      Fin.forall_fin_one, Fin.val_zero, zero_add, renyiDigit_one_eq, Matrix.cons_val_zero,
      Set.mem_univ, and_true]
  rw [hset]
  exact (condExp_prod_univ_renyiExtPastSigma_zero hN (measurableSet_renyiCylinder N ![i])).trans
    (Eventually.of_forall fun p ↦
      renyiCondMeasure_real_renyiCylinder_one hN hi (renyiExtState N 0 p))
/-- Conditional probability of $\{\overline{a}_{l+1} = i\}$ given $\sigma(\overline{a}_l,
\overline{a}_{l-1}, \ldots)$ equals $P_{N, i}(\overline{s}_l)$ almost everywhere under
`renyiExtMeasure N` for $2 \le N \le i$ and $l \in \mathbb{Z}$. -/
theorem condExp_renyiExtDigit_add_one_eq_renyiExtPastSigma {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    (l : ℤ) :
    (renyiExtMeasure N)[{p : I × I |
      renyiExtDigit N (l + 1) p = (i : ℕ∞)}.indicator (1 : I × I → ℝ) |
      renyiExtPastSigma N l] =ᵐ[renyiExtMeasure N]
      fun p ↦ renyiTransProb N i (renyiExtState N l p : ℝ) := by
  have hset : {p : I × I | renyiExtDigit N (l + 1) p = (i : ℕ∞)} =
      renyiNatExtZPow N l ⁻¹' (renyiCylinder N ![i] ×ˢ Set.univ) := by
    ext p
    simp only [Set.mem_ofPred_eq, renyiExtDigit_def, add_sub_cancel_right, Set.mem_preimage,
      Set.mem_prod, mem_renyiCylinder_iff, Fin.forall_fin_one, Fin.val_zero, zero_add,
      renyiDigit_one_eq, Matrix.cons_val_zero, Set.mem_univ, and_true]
  rw [hset]
  exact (condExp_preimage_renyiNatExtZPow_prod_univ hN l (measurableSet_renyiCylinder N ![i])).trans
    (Eventually.of_forall fun p ↦
      renyiCondMeasure_real_renyiCylinder_one hN hi (renyiExtState N l p))

/-! ### 2. State Markov Chain, Generalized Brodén–Borel–Lévy Formula, and Future Conditional Law -/

/-- Branch index injectivity: for $1 \le N$ and fixed $s \in I$, `i ↦ renyiBranch N i s` is
injective on $\{i \in \mathbb{N} \mid N \le i\}$. -/
theorem renyiBranch_right_injOn {N : ℕ} (hN : 1 ≤ N) (s : I) :
    Set.InjOn (fun i : ℕ ↦ renyiBranch N i s) {i : ℕ | N ≤ i} := by
  intro i₁ hi₁ i₂ hi₂ heq
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hd₁ : (0 : ℝ) < (s : ℝ) + i₁ := by
    have : (1 : ℝ) ≤ i₁ := by exact_mod_cast hN.trans hi₁
    linarith [s.2.1]
  have hd₂ : (0 : ℝ) < (s : ℝ) + i₂ := by
    have : (1 : ℝ) ≤ i₂ := by exact_mod_cast hN.trans hi₂
    linarith [s.2.1]
  have hcoe := congr_arg (Subtype.val : I → ℝ) heq
  rw [coe_renyiBranch hN hi₁ s, coe_renyiBranch hN hi₂ s] at hcoe
  have hdiv : (N : ℝ) / ((s : ℝ) + i₁) = (N : ℝ) / ((s : ℝ) + i₂) := by linarith
  rw [div_eq_div_iff hd₁.ne' hd₂.ne'] at hdiv
  have hlin : (s : ℝ) + i₁ = (s : ℝ) + i₂ := mul_left_cancel₀ hN_ne hdiv.symm
  exact_mod_cast (show (i₁ : ℝ) = i₂ by linarith)
/-- Exact event identity $\{s^t_{N, n+1} = u_{N, i}(s^t_{N, n})\} = \{a_{n+1} = i\}$ on $I$ for
$1 \le N \le i$. -/
theorem setOf_renyiState_succ_eq_renyiBranch {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i)
    (t : I) (n : ℕ) :
    {x : I | renyiState N t (n + 1) x = renyiBranch N i (renyiState N t n x)} =
      {x : I | renyiDigit N (n + 1) x = (i : ℕ∞)} := by
  ext x; simp only [Set.mem_ofPred_eq, renyiState_succ]
  by_cases htop : renyiDigit N (n + 1) x = ⊤
  · rw [htop, renyiExtBranch_top]
    exact ⟨fun h1 ↦ absurd h1.symm (renyiBranch_ne_one hN hi _), fun h ↦ absurd h (by simp)⟩
  · have hor : x ≠ 1 ∨ 2 ≤ n + 1 := by
      by_cases hx1 : x = 1
      · right; subst hx1; by_contra hn; have : n = 0 := by omega
        subst this; simp at htop
      · exact Or.inl hx1
    rw [renyiDigit_eq_coe_renyiNatDigit N hor, renyiExtBranch_coe, Nat.cast_inj]
    exact ⟨fun h ↦ renyiBranch_right_injOn hN (renyiState N t n x) (le_renyiNatDigit hN hor) hi h,
      fun h ↦ by rw [h]⟩
/-- `renyiState N t n` is measurable with respect to `renyiPastSigma N n`. -/
theorem measurable_renyiState_renyiPastSigma (N : ℕ) (t : I) (n : ℕ) :
    Measurable[renyiPastSigma N n] (renyiState N t n) := by
  induction n with
  | zero =>
    have h0 : renyiState N t 0 = fun _ ↦ t := funext (renyiState_zero N t)
    rw [h0]
    exact @measurable_const I I _ (renyiPastSigma N 0) t
  | succ n ih =>
    have hd : Measurable[renyiPastSigma N (n + 1)] (renyiDigit N (n + 1)) :=
      @Measurable.of_comap_le I ℕ∞ (renyiPastSigma N (n + 1)) _ (renyiDigit N (n + 1))
        (by
          rw [renyiPastSigma_def]
          exact le_iSup (fun j : Fin (n + 1) ↦
            MeasurableSpace.comap (renyiDigit N (j.1 + 1)) inferInstance) (Fin.last n))
    have hs : Measurable[renyiPastSigma N (n + 1)] (renyiState N t n) :=
      ih.mono (renyiPastSigma_mono N n.le_succ) le_rfl
    have hsucc : renyiState N t (n + 1) =
        fun x ↦ renyiExtBranch N (renyiDigit N (n + 1) x) (renyiState N t n x) :=
      funext (renyiState_succ N t n)
    rw [hsucc]
    exact (measurable_renyiExtBranch N).comp (mα := renyiPastSigma N (n + 1)) (hd.prodMk hs)
/-- Conditional expectation of $R_N^{-n}(E)$ given `renyiPastSigma N n` under `renyiCondMeasure N t`
equals $\rho^{s^t_{N, n}}_N(E)$ almost everywhere for $2 \le N$, $t \in I$, $n \in \mathbb{N}$, and
Borel $E \subseteq I$. -/
theorem condExp_preimage_iterate_renyiMap {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) {E : Set I}
    (hE : MeasurableSet E) :
    (renyiCondMeasure N t)[((renyiMap N)^[n] ⁻¹' E).indicator (1 : I → ℝ) | renyiPastSigma N n]
      =ᵐ[renyiCondMeasure N t] fun u ↦ (renyiCondMeasure N (renyiState N t n u)).real E := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : renyiPastSigma N 0 = ⊥ := by simp [renyiPastSigma_def]
    rw [hbot, Function.iterate_zero, Set.preimage_id_eq, condExp_bot]
    have hint : (∫ x : I, E.indicator (1 : I → ℝ) x ∂renyiCondMeasure N t) =
        (renyiCondMeasure N t).real E := by
      rw [integral_indicator hE]
      change ∫ _ in E, (1 : ℝ) ∂renyiCondMeasure N t = _
      rw [setIntegral_const, smul_eq_mul, mul_one]
    exact Eventually.of_forall fun u ↦ by simp [hint]
  · let f : I → ℝ := ((renyiMap N)^[n] ⁻¹' E).indicator 1
    let g : I → ℝ := fun u ↦ (renyiCondMeasure N (renyiState N t n u)).real E
    have hf_meas : MeasurableSet ((renyiMap N)^[n] ⁻¹' E) := ((measurable_renyiMap N).iterate n) hE
    have hf_int : Integrable f (renyiCondMeasure N t) :=
      (integrable_const (1 : ℝ)).indicator hf_meas
    have hg_m : Measurable[renyiPastSigma N n] g :=
      (measurable_renyiCondMeasure_real_apply N hE).comp
        (measurable_renyiState_renyiPastSigma N t n)
    have hg_int : Integrable g (renyiCondMeasure N t) := by
      refine Integrable.of_bound ((hg_m.mono (renyiPastSigma_le N n) le_rfl).aestronglyMeasurable)
        1 (Eventually.of_forall fun u ↦ ?_)
      have := isProbabilityMeasure_renyiCondMeasure hN (renyiState N t n u)
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    refine (ae_eq_condExp_of_forall_setIntegral_eq (renyiPastSigma_le N n) hf_int
      (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
      (hg_m.stronglyMeasurable.aestronglyMeasurable)).symm
    obtain ⟨W, hW, hsW⟩ := (measurableSet_renyiPastSigma_iff (Nat.one_le_of_lt hN) hn s).1 hs
    have hs_ae : s =ᵐ[renyiCondMeasure N t] ⋃ w : ↑W, renyiCylinder N w.1 := by
      rw [eventuallyEqSet_iff]
      have hne1 : ∀ᵐ x ∂(renyiCondMeasure N t), x ≠ (1 : I) := by
        change (renyiCondMeasure N t) {x : I | ¬x ≠ (1 : I)} = 0
        simp [measure_singleton]
      filter_upwards [hne1] with x hx1
      have hx_s : x ∈ s ↔ x ∈ s \ {(1 : I)} := by simp [hx1]
      rw [hx_s, hsW, Set.mem_iUnion₂]
      simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
    have hdisj : Pairwise (Disjoint on fun w : ↑W ↦ renyiCylinder N w.1) :=
      fun w₁ w₂ hne ↦ disjoint_renyiCylinder N (Subtype.coe_ne_coe.2 hne)
    rw [setIntegral_congr_set hs_ae, setIntegral_congr_set hs_ae]
    change ∫ u in ⋃ w : ↑W, renyiCylinder N w.1, g u ∂(renyiCondMeasure N t) =
      ∫ u in ⋃ w : ↑W, renyiCylinder N w.1, f u ∂(renyiCondMeasure N t)
    rw [integral_iUnion (fun w : ↑W ↦ measurableSet_renyiCylinder N w.1) hdisj hg_int.integrableOn,
      integral_iUnion (fun w : ↑W ↦ measurableSet_renyiCylinder N w.1) hdisj hf_int.integrableOn]
    refine tsum_congr fun w ↦ ?_
    have hg_cyl : ∫ u in renyiCylinder N w.1, g u ∂(renyiCondMeasure N t) =
        (renyiCondMeasure N t).real (renyiCylinder N w.1) *
          (renyiCondMeasure N (renyiWordState N t w.1)).real E := by
      have hg_eq : Set.EqOn g (fun _ ↦ (renyiCondMeasure N (renyiWordState N t w.1)).real E)
          (renyiCylinder N w.1) := fun u hu ↦ by
        dsimp only [g]; rw [renyiState_eq_renyiWordState_of_mem t hu]
      rw [setIntegral_congr_fun (measurableSet_renyiCylinder N w.1) hg_eq,
        setIntegral_const, smul_eq_mul]
    have hf_cyl : ∫ u in renyiCylinder N w.1, f u ∂(renyiCondMeasure N t) =
        (renyiCondMeasure N t).real (renyiCylinder N w.1) *
          (renyiCondMeasure N (renyiWordState N t w.1)).real E := by
      dsimp only [f]
      rw [setIntegral_indicator hf_meas]
      change ∫ _ in renyiCylinder N w.1 ∩ (renyiMap N)^[n] ⁻¹' E, (1 : ℝ) ∂renyiCondMeasure N t = _
      rw [setIntegral_const, smul_eq_mul, mul_one,
        renyiCondMeasure_real_cylinder_inter_preimage hN t (hW w.1 w.2) hE]
    rw [hg_cyl, hf_cyl]
/-- Conditional probability of $\{a_{n+1} = i\}$ given `renyiPastSigma N n` under
`renyiCondMeasure N t` equals $P_{N, i}(s^t_{N, n})$ almost everywhere for $2 \le N \le i$. -/
theorem condExp_renyiDigit_succ_eq_renyiPastSigma {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    (t : I) (n : ℕ) :
    (renyiCondMeasure N t)[{x : I | renyiDigit N (n + 1) x = (i : ℕ∞)}.indicator (1 : I → ℝ) |
      renyiPastSigma N n] =ᵐ[renyiCondMeasure N t]
      fun x ↦ renyiTransProb N i (renyiState N t n x : ℝ) := by
  have hset : {x : I | renyiDigit N (n + 1) x = (i : ℕ∞)} =
      (renyiMap N)^[n] ⁻¹' renyiCylinder N ![i] := by
    ext x
    simp only [Set.mem_ofPred_eq, renyiDigit_def, Nat.add_sub_cancel, Set.mem_preimage,
      mem_renyiCylinder_iff, Fin.forall_fin_one, Fin.val_zero, Matrix.cons_val_zero,
      renyiDigit_def, Function.iterate_zero, id_eq]
  rw [hset]
  exact (condExp_preimage_iterate_renyiMap hN t n (measurableSet_renyiCylinder N ![i])).trans
    (Eventually.of_forall fun x ↦
      renyiCondMeasure_real_renyiCylinder_one hN hi (renyiState N t n x))
/-- Conditional probability of $\{a_{n+1} = i\}$ given $\sigma(s^t_{N, n})$ under
`renyiCondMeasure N t` equals $P_{N, i}(s^t_{N, n})$ almost everywhere for $2 \le N \le i$. -/
theorem condExp_renyiDigit_succ_eq_comap_renyiState {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    (t : I) (n : ℕ) :
    (renyiCondMeasure N t)[{x : I | renyiDigit N (n + 1) x = (i : ℕ∞)}.indicator (1 : I → ℝ) |
      MeasurableSpace.comap (renyiState N t n) inferInstance] =ᵐ[renyiCondMeasure N t]
      fun x ↦ renyiTransProb N i (renyiState N t n x : ℝ) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have hP : Measurable fun s : I ↦ renyiTransProb N i (s : ℝ) := by
    have hP0 : (fun s : I ↦ renyiTransProb N i (s : ℝ)) =
        fun s : I ↦ ((s : ℝ) + (N : ℝ) - 1) /
          (((s : ℝ) + (i : ℝ)) * ((s : ℝ) + (i : ℝ) - 1)) :=
      funext (fun s ↦ renyiTransProb_def N i (s : ℝ))
    rw [hP0]
    exact ((measurable_subtype_coe.add measurable_const).sub measurable_const).div
      ((measurable_subtype_coe.add measurable_const).mul
        ((measurable_subtype_coe.add measurable_const).sub measurable_const))
  let m₁ : MeasurableSpace I := MeasurableSpace.comap (renyiState N t n) inferInstance
  have hm₁₂ : m₁ ≤ renyiPastSigma N n := (measurable_renyiState_renyiPastSigma N t n).comap_le
  have hm₁ : m₁ ≤ (Subtype.instMeasurableSpace : MeasurableSpace I) :=
    @le_trans (MeasurableSpace I) _ m₁ (renyiPastSigma N n) Subtype.instMeasurableSpace
      hm₁₂ (renyiPastSigma_le N n)
  let f : I → ℝ := {x : I | renyiDigit N (n + 1) x = (i : ℕ∞)}.indicator 1
  let g : I → ℝ := fun x ↦ renyiTransProb N i (renyiState N t n x : ℝ)
  have hf_int : Integrable f (renyiCondMeasure N t) :=
    (integrable_const (1 : ℝ)).indicator
      ((measurable_renyiDigit N (n + 1)) (measurableSet_singleton _))
  have hg_m₁ : @Measurable I ℝ m₁ _ g :=
    @Measurable.comp I I ℝ m₁ Subtype.instMeasurableSpace _ _ _ hP
      (@Measurable.of_comap_le I I m₁ _ (renyiState N t n) le_rfl)
  have hg_m : @Measurable I ℝ Subtype.instMeasurableSpace _ g :=
    @Measurable.mono I ℝ m₁ Subtype.instMeasurableSpace _ _ _ hg_m₁ hm₁ le_rfl
  have hg_int : Integrable g (renyiCondMeasure N t) := by
    refine Integrable.of_bound hg_m.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    have hle1 : renyiTransProb N i (renyiState N t n x : ℝ) ≤ 1 := by
      have hhas := hasSum_renyiTransProb hN (renyiState N t n x).2.1
      have hterm := hhas.summable.le_tsum (i - N) fun k _ ↦
        renyiTransProb_nonneg hN (Nat.le_add_right N k) (renyiState N t n x).2.1
      rwa [Nat.add_sub_of_le hi, hhas.tsum_eq] at hterm
    rw [Real.norm_of_nonneg (renyiTransProb_nonneg hN hi (renyiState N t n x).2.1)]
    exact hle1
  have hcond₂ := condExp_renyiDigit_succ_eq_renyiPastSigma hN hi t n
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hf_int
    (fun s _ _ ↦ hg_int.integrableOn)
    (fun s hs _ ↦ ?_) (hg_m₁.stronglyMeasurable.aestronglyMeasurable)).symm
  rw [← setIntegral_congr_ae (hm₁ s hs) (hcond₂.mono fun _ hx _ ↦ hx),
    setIntegral_condExp (renyiPastSigma_le N n) hf_int (hm₁₂ s hs)]
/-- Conditional probability of $\{s^t_{N, n+1} = u_{N, i}(s^t_{N, n})\}$ given `renyiPastSigma N n`
under `renyiCondMeasure N t` equals $P_{N, i}(s^t_{N, n})$ almost everywhere ($2 \le N \le i$). -/
theorem condExp_renyiState_succ_eq_renyiPastSigma {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    (t : I) (n : ℕ) :
    (renyiCondMeasure N t)[{x : I |
      renyiState N t (n + 1) x = renyiBranch N i (renyiState N t n x)}.indicator (1 : I → ℝ) |
      renyiPastSigma N n] =ᵐ[renyiCondMeasure N t]
      fun x ↦ renyiTransProb N i (renyiState N t n x : ℝ) := by
  rw [setOf_renyiState_succ_eq_renyiBranch (Nat.one_le_of_lt hN) hi t n]
  exact condExp_renyiDigit_succ_eq_renyiPastSigma hN hi t n
/-- Markov property of $(s^t_{N, n})_{n \in \mathbb{N}}$: conditional probability of
$\{s^t_{N, n+1} = u_{N, i}(s^t_{N, n})\}$ given $\sigma(s^t_{N, n})$ under `renyiCondMeasure N t`
equals $P_{N, i}(s^t_{N, n})$ almost everywhere ($2 \le N \le i$). -/
theorem condExp_renyiState_succ_eq_comap_renyiState {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i)
    (t : I) (n : ℕ) :
    (renyiCondMeasure N t)[{x : I |
      renyiState N t (n + 1) x = renyiBranch N i (renyiState N t n x)}.indicator (1 : I → ℝ) |
      MeasurableSpace.comap (renyiState N t n) inferInstance] =ᵐ[renyiCondMeasure N t]
      fun x ↦ renyiTransProb N i (renyiState N t n x : ℝ) := by
  rw [setOf_renyiState_succ_eq_renyiBranch (Nat.one_le_of_lt hN) hi t n]
  exact condExp_renyiDigit_succ_eq_comap_renyiState hN hi t n
/-- Pushforward Markov step law for `renyiState N t (n + 1)` under `renyiCondMeasure N t` for
$2 \le N$ and Borel $B \subseteq I$. -/
theorem renyiCondMeasure_real_preimage_renyiState_succ {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ)
    {B : Set I} (hB : MeasurableSet B) :
    (renyiCondMeasure N t).real (renyiState N t (n + 1) ⁻¹' B) =
      ∫ s : I, (∑' k : ℕ, B.indicator (fun _ ↦ renyiTransProb N (N + k) (s : ℝ))
        (renyiBranch N (N + k) s)) ∂((renyiCondMeasure N t).map (renyiState N t n)) := by
  classical
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  let μ : Measure I := renyiCondMeasure N t
  let ν : Measure I := μ.map (renyiState N t n)
  let φ : ℕ → I → ℝ := fun k s ↦
    B.indicator (fun _ ↦ renyiTransProb N (N + k) (s : ℝ)) (renyiBranch N (N + k) s)
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦ by
    have hP : Measurable fun s : I ↦ renyiTransProb N (N + k) (s : ℝ) := by
      simp_rw [renyiTransProb_def]
      exact ((measurable_subtype_coe.add measurable_const).sub measurable_const).div
        ((measurable_subtype_coe.add measurable_const).mul
          ((measurable_subtype_coe.add measurable_const).sub measurable_const))
    have hB_pre : MeasurableSet (renyiBranch N (N + k) ⁻¹' B) :=
      measurable_renyiBranch N (N + k) hB
    have heq : φ k = (renyiBranch N (N + k) ⁻¹' B).indicator
        (fun s : I ↦ renyiTransProb N (N + k) (s : ℝ)) := funext fun s ↦ by
      simp [φ, Set.indicator_apply]
    rw [heq]; exact hP.indicator hB_pre
  have hφ_nn : ∀ k (s : I), 0 ≤ φ k s := fun k s ↦ by
    dsimp only [φ]; rw [Set.indicator_apply]; split_ifs
    · exact renyiTransProb_nonneg hN (Nat.le_add_right N k) s.2.1
    · exact le_rfl
  have hφ_le : ∀ k (s : I), φ k s ≤ renyiTransProb N (N + k) (s : ℝ) := fun k s ↦ by
    dsimp only [φ]; rw [Set.indicator_apply]; split_ifs
    · exact le_rfl
    · exact renyiTransProb_nonneg hN (Nat.le_add_right N k) s.2.1
  have hφ_sum : ∀ s : I, Summable (fun k ↦ φ k s) := fun s ↦
    Summable.of_nonneg_of_le (fun k ↦ hφ_nn k s) (fun k ↦ hφ_le k s)
      (hasSum_renyiTransProb hN s.2.1).summable
  have hφ_tsum_le : ∀ s : I, (∑' k : ℕ, φ k s) ≤ 1 := fun s ↦
    (Summable.tsum_le_tsum (fun k ↦ hφ_le k s) (hφ_sum s)
      (hasSum_renyiTransProb hN s.2.1).summable).trans_eq (tsum_renyiTransProb hN s.2.1)
  let D : ℕ → Set I := fun k ↦ {x : I | renyiDigit N (n + 1) x = ((N + k : ℕ) : ℕ∞)}
  let S : ℕ → Set I := fun k ↦ renyiState N t n ⁻¹' (renyiBranch N (N + k) ⁻¹' B)
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦
    (measurable_renyiDigit N (n + 1)) (measurableSet_singleton _)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (measurable_renyiState N t n) (measurable_renyiBranch N (N + k) hB)
  have hpre_ae : renyiState N t (n + 1) ⁻¹' B =ᵐ[μ] ⋃ k : ℕ, D k ∩ S k := by
    rw [eventuallyEqSet_iff, ae_iff]
    refine nonpos_iff_eq_zero.1 ((measure_mono (t := {(1 : I)}) fun x hx ↦ ?_).trans_eq
      (measure_singleton (1 : I)))
    by_contra hx1
    have hx1' : x ≠ 1 := Set.mem_singleton_iff.not.1 hx1
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, D, S] at hx
    refine hx ⟨fun hB' ↦ ?_, fun ⟨k, hkD, hkS⟩ ↦ ?_⟩
    · refine ⟨renyiNatDigit N (n + 1) x - N, ?_, ?_⟩
      · rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx1'), Nat.cast_inj,
          Nat.add_sub_of_le (le_renyiNatDigit hN1 (Or.inl hx1'))]
      · rwa [renyiState_succ, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx1'), renyiExtBranch_coe,
          ← Nat.add_sub_of_le (le_renyiNatDigit hN1 (Or.inl hx1'))] at hB'
    · rwa [renyiState_succ, hkD, renyiExtBranch_coe]
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ D k ∩ S k) := fun k₁ k₂ hne ↦
    Set.disjoint_left.2 fun x hx1 hx2 ↦
      hne (Nat.add_left_cancel (Nat.cast_inj.1 (hx1.1.symm.trans hx2.1)))
  have hterm : ∀ k : ℕ, μ (D k ∩ S k) = ∫⁻ s, ENNReal.ofReal (φ k s) ∂ν := fun k ↦ by
    have hSk_past : @MeasurableSet I (renyiPastSigma N n) (S k) :=
      (measurable_renyiState_renyiPastSigma N t n) (measurable_renyiBranch N (N + k) hB)
    have hf_int : Integrable ((D k).indicator (1 : I → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hD_meas k)
    have hφk_int : Integrable (φ k) ν :=
      Integrable.of_bound (hφ_meas k).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (hφ_nn k s)]
        exact (hφ_le k s).trans (((hasSum_renyiTransProb hN s.2.1).summable.le_tsum k fun m _ ↦
          renyiTransProb_nonneg hN (Nat.le_add_right N m) s.2.1).trans_eq
          (hasSum_renyiTransProb hN s.2.1).tsum_eq))
    have hint_eq : μ.real (D k ∩ S k) = ∫ s, φ k s ∂ν := by
      have h1 : μ.real (D k ∩ S k) = ∫ x in S k, (D k).indicator (1 : I → ℝ) x ∂μ := by
        rw [setIntegral_indicator (hD_meas k)]
        change _ = ∫ _ in S k ∩ D k, (1 : ℝ) ∂μ
        rw [setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      rw [h1, ← setIntegral_condExp (renyiPastSigma_le N n) hf_int hSk_past,
        setIntegral_congr_ae (hS_meas k)
          ((condExp_renyiDigit_succ_eq_renyiPastSigma hN (Nat.le_add_right N k) t n).mono
            fun _ hx _ ↦ hx),
        ← integral_indicator (hS_meas k),
        integral_map (measurable_renyiState N t n).aemeasurable (hφ_meas k).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [S, φ, Set.indicator_apply]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (D k ∩ S k)), ← measureReal_def, hint_eq,
      ofReal_integral_eq_lintegral_ofReal hφk_int (Eventually.of_forall (hφ_nn k))]
  have htsum_meas : Measurable (fun s : I ↦ ∑' k : ℕ, φ k s) := by
    have heq : (fun s : I ↦ ∑' k : ℕ, φ k s) =
        fun s : I ↦ ENNReal.toReal (∑' k : ℕ, ENNReal.ofReal (φ k s)) := funext fun s ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hφ_nn k s) (hφ_sum s),
        ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ hφ_nn k s)]
    rw [heq]
    refine ENNReal.measurable_toReal.comp ?_
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun F ↦ F.measurable_sum fun k _ ↦ ENNReal.measurable_ofReal.comp (hφ_meas k)
  have htsum_int : Integrable (fun s : I ↦ ∑' k : ℕ, φ k s) ν :=
    Integrable.of_bound htsum_meas.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ hφ_nn k s)]; exact hφ_tsum_le s)
  have hlhs_enn : μ (renyiState N t (n + 1) ⁻¹' B) =
      ENNReal.ofReal (∫ s, (∑' k : ℕ, φ k s) ∂ν) := by
    rw [measure_congr hpre_ae, measure_iUnion hdisj fun k ↦ (hD_meas k).inter (hS_meas k)]
    simp_rw [hterm]
    have hl : (∑' k : ℕ, ∫⁻ s, ENNReal.ofReal (φ k s) ∂ν) =
        ∫⁻ s, ∑' k : ℕ, ENNReal.ofReal (φ k s) ∂ν :=
      (lintegral_tsum fun k ↦ (ENNReal.measurable_ofReal.comp (hφ_meas k)).aemeasurable).symm
    have hcongr : (∫⁻ s, ∑' k : ℕ, ENNReal.ofReal (φ k s) ∂ν) =
        ∫⁻ s, ENNReal.ofReal (∑' k : ℕ, φ k s) ∂ν :=
      lintegral_congr fun s ↦
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hφ_nn k s) (hφ_sum s)).symm
    rw [hl, hcongr, ← ofReal_integral_eq_lintegral_ofReal htsum_int
        (Eventually.of_forall fun s ↦ tsum_nonneg fun k ↦ hφ_nn k s)]
  rw [measureReal_def, hlhs_enn,
    ENNReal.toReal_ofReal (integral_nonneg fun s ↦ tsum_nonneg fun k ↦ hφ_nn k s)]
/-- Generalized Brodén–Borel–Lévy conditional distribution formula: for $2 \le N$, $t \in I$,
$n \in \mathbb{N}$, and $x \in I$, $\rho^t_N(R_N^n < x \mid a_1, \ldots, a_n) =
N x / (N - (1 - x)(1 - s^t_{N, n}))$ almost everywhere under `renyiCondMeasure N t`. -/
theorem condExp_preimage_iterate_renyiMap_Iio {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) (x : I) :
    (renyiCondMeasure N t)[((renyiMap N)^[n] ⁻¹' Set.Iio x).indicator (1 : I → ℝ) |
      renyiPastSigma N n] =ᵐ[renyiCondMeasure N t]
      fun u ↦ (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (renyiState N t n u : ℝ))) :=
  (condExp_preimage_iterate_renyiMap hN t n measurableSet_Iio).trans
    (Eventually.of_forall fun u ↦ renyiCondMeasure_real_Iio hN (renyiState N t n u) x)
/-- For $1 \le N$ and $1 \le n$, the range of `(renyiMap N)^[n]` is precisely
$I \setminus \{1\}$. -/
theorem range_iterate_renyiMap {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Set.range ((renyiMap N)^[n]) = Set.univ \ {(1 : I)} := by
  ext y; simp only [Set.mem_range, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨x, rfl⟩; exact iterate_renyiMap_ne_one N hn x, fun hy ↦ ?_⟩
  refine ⟨(renyiBranch N N)^[n] y, ?_⟩
  have hinv : ∀ k : ℕ, ∀ z : I, z ≠ 1 → (renyiMap N)^[k] ((renyiBranch N N)^[k] z) = z := by
    intro k; induction k with
    | zero => intro z _; rfl
    | succ k ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      exact (congr_arg (renyiMap N) (ih (renyiBranch N N z) (renyiBranch_ne_one hN le_rfl z))).trans
        (renyiMap_renyiBranch hN le_rfl hz)
  exact hinv n y hy
/-- For $2 \le N$, $n \in \mathbb{N}$, and $A \in \mathcal{B}^\infty_{n+1}$, the forward image
`(renyiMap N)^[n] '' A` is Borel measurable on $I$. -/
theorem measurableSet_image_iterate_renyiMap {N : ℕ} (hN : 2 ≤ N) (n : ℕ) {A : Set I}
    (hA : @MeasurableSet I (renyiFutureSigma N (n + 1)) A) :
    MeasurableSet ((renyiMap N)^[n] '' A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using renyiFutureSigma_le N 1 A hA
  · rw [renyiFutureSigma_eq_comap hN (Nat.succ_pos n), show n + 1 - 1 = n by omega] at hA
    rcases hA with ⟨E, hE, rfl⟩
    rw [Set.image_preimage_eq_inter_range, range_iterate_renyiMap (Nat.one_le_of_lt hN) hn]
    exact hE.inter (MeasurableSet.univ.diff (measurableSet_singleton (1 : I)))
/-- Conditional expectation of any future event $A \in \mathcal{B}^\infty_{n+1}$ given
`renyiPastSigma N n` under `renyiCondMeasure N t` equals $\rho^{s^t_{N, n}}_N(R_N^n(A))$ almost
everywhere for $2 \le N$. -/
theorem condExp_renyiFutureSigma_succ {N : ℕ} (hN : 2 ≤ N) (t : I) (n : ℕ) {A : Set I}
    (hA : @MeasurableSet I (renyiFutureSigma N (n + 1)) A) :
    (renyiCondMeasure N t)[A.indicator (1 : I → ℝ) | renyiPastSigma N n]
      =ᵐ[renyiCondMeasure N t]
      fun u ↦ (renyiCondMeasure N (renyiState N t n u)).real ((renyiMap N)^[n] '' A) := by
  have hE_eq := hA
  rw [renyiFutureSigma_eq_comap hN (Nat.succ_pos n), show n + 1 - 1 = n by omega] at hE_eq
  rcases hE_eq with ⟨E, hE, rfl⟩
  refine (condExp_preimage_iterate_renyiMap hN t n hE).trans (Eventually.of_forall fun u ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Set.image_preimage_eq_inter_range, range_iterate_renyiMap (Nat.one_le_of_lt hN) hn,
      show E ∩ (Set.univ \ {(1 : I)}) = E \ {(1 : I)} by ext z; simp]
    simp_rw [measureReal_def, measure_sdiff_null (measure_singleton (1 : I))]
/-- Cylinder conditional probability formula: for $2 \le N$, $t \in I$,
$A \in \mathcal{B}^\infty_{n+1}$, and any admissible $n$-word $w$,
$\rho^t_N(A \cap I(w)) / \rho^t_N(I(w)) = \rho^{s^t_{N, n}(w)}_N(R_N^n(A))$. -/
theorem renyiCondMeasure_real_inter_renyiCylinder_div {N n : ℕ} (hN : 2 ≤ N) (t : I) {A : Set I}
    (hA : @MeasurableSet I (renyiFutureSigma N (n + 1)) A) {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) :
    (renyiCondMeasure N t).real (A ∩ renyiCylinder N w) /
      (renyiCondMeasure N t).real (renyiCylinder N w) =
      (renyiCondMeasure N (renyiWordState N t w)).real ((renyiMap N)^[n] '' A) := by
  have hE_eq := hA
  rw [renyiFutureSigma_eq_comap hN (Nat.succ_pos n), show n + 1 - 1 = n by omega] at hE_eq
  rcases hE_eq with ⟨E, hE, rfl⟩
  have hpos := (renyiCondMeasure_real_renyiCylinder_pos hN t hw).ne'
  rw [Set.inter_comm, renyiCondMeasure_real_cylinder_inter_preimage hN t hw hE,
    mul_div_cancel_left₀ _ hpos]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Set.image_preimage_eq_inter_range, range_iterate_renyiMap (Nat.one_le_of_lt hN) hn,
      show E ∩ (Set.univ \ {(1 : I)}) = E \ {(1 : I)} by ext z; simp,
      measureReal_def, measureReal_def, measure_sdiff_null (measure_singleton (1 : I))]

end Papers.arxiv_2309_12649
end
