module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v1, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17777.PropositionOne
public import Papers.arxiv_2310_17777.StrongTractability
public import Papers.arxiv_2310_17777.Tractability

import Mathlib.Analysis.PSeries

/-!
# Examples of Generalized Tractability and Kritzer–Woźniakowski Equivalence

Formalizes Table 2 and Section 3 (`\label{sec:examples}`, Examples 1–6) of
Emenike, Hickernell, and Kritzer (*A Unified Treatment of Tractability for Approximation Problems
Defined on Hilbert Spaces*), instantiating `StrongTractability` and `Tractability` on six
tractability families, bridging exponential polynomial tractability to `PropositionOne`, and
giving a concrete diagonal witness on `ℓ²(ℕ, ℝ)`.

## Main declarations

* Example 1: `Papers.arxiv_2310_17777.algPolyTractFun`, `_def`, `TZero_algPolyTractFun`,
  `isTractabilityFun_algPolyTractFun`, `algStrongPolyTractFun`, `_def`,
  `TZero_algStrongPolyTractFun`, `isTractabilityFun_algStrongPolyTractFun`,
  `exists_isTractable_algPolyTractFun_iff`, `algPolyTractableClosure_eq`,
  `optAlgPolyTractableParams_eq`, `exists_isStronglyTractable_algStrongPolyTractFun_iff`,
  `algStrongPoly_opt_sInf`.
* Example 2: `Papers.arxiv_2310_17777.expPolyTractFun`, `_def`, `TZero_expPolyTractFun`,
  `isTractabilityFun_expPolyTractFun`, `expStrongPolyTractFun`, `_def`,
  `TZero_expStrongPolyTractFun`, `isTractabilityFun_expStrongPolyTractFun`,
  `exists_isTractable_expPolyTractFun_iff_expPolySumCond`, `expPolyTractableClosure_eq`,
  `optExpPolyTractableParams_eq`,
  `exists_isStronglyTractable_expStrongPolyTractFun_iff_expStrongPolySumCond`,
  `expStrongPoly_opt_sInf`, `exists_isTractable_expPolyTractFun_iff_kw`,
  `exists_isStronglyTractable_expStrongPolyTractFun_iff_kw`.
* Example 3: `Papers.arxiv_2310_17777.sepTractFun`, `_def`, `TZero_sepTractFun`,
  `isTractabilityFun_sepTractFun`, `sepStrongTractFun`, `_def`, `TZero_sepStrongTractFun`,
  `isTractabilityFun_sepStrongTractFun`, `exists_isTractable_sepTractFun_iff`,
  `exists_isStronglyTractable_sepStrongTractFun_iff`, `sepStrongTract_opt_sInf`.
* Example 4: `Papers.arxiv_2310_17777.nonSepTractFun`, `_def`, `TZero_nonSepTractFun`,
  `isTractabilityFun_nonSepTractFun`, `exists_isTractable_nonSepTractFun_iff`.
* Example 5: `Papers.arxiv_2310_17777.algQuasiPolyTractFun`, `_def`, `_eq`,
  `TZero_algQuasiPolyTractFun`, `isTractabilityFun_algQuasiPolyTractFun`,
  `exists_isTractable_algQuasiPolyTractFun_iff`.
* Example 6: `Papers.arxiv_2310_17777.expQuasiPolyTractFun`, `_def`, `_eq`,
  `TZero_expQuasiPolyTractFun`, `isTractabilityFun_expQuasiPolyTractFun`,
  `exists_isTractable_expQuasiPolyTractFun_iff`.
* Witness: `Papers.arxiv_2310_17777.geoDiagSol`, `_def`, `singVal_geoDiagSol`,
  `isCompactOperator_geoDiagSol`, `infinite_pos_singularValue_geoDiagSol`,
  `isStronglyTractable_geoDiagSol_expStrongPoly`, `isTractable_geoDiagSol_algPoly`,
  `isTractable_geoDiagSol_algQuasiPoly`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v1`): Table 2
  (`\label{tab:commonT}`, lines 255–277), Section 3 (`\label{sec:examples}`, lines 555–750).

## Formalization Notes

* `\eqref{eq:Tlim}` assumes divergence at `\vp = 0`; `IsTractabilityFun` scopes divergence to
  `\forall j, 0 < p j`.
* Examples 1–2 omit `0 \le p^*, 0 \le q^*`, write `\{p^*, q^*\}` for `\{(p^*, q^*)\}`, and retain
  an unused `d` quantifier in strong subcases.
* Example 3 declares `\phi, \psi` on `(0, \infty)` and scaling/summability for `p, q > 0` while
  defining `T` on `[0, \infty)^2`; we assume hypotheses on `0 \le p, q`, `1 \le \tau`.
* Example 4 omits divergence and right-continuity of `\hat{\phi}`, omits `\exp` in `\lceil L_p
  \exp(p \hat{\phi}(0) \hat{\psi}(d)) \rceil`, and omits `< \infty` and summability.
* Example 5 writes `\max\{1, \lambda_{i,d}\}` instead of `\max\{1, \lambda_{i,d}^{-1}\}`.
-/

public section

namespace Papers.arxiv_2310_17777

open Filter Topology

/-! ### 0. Shared Real-Analysis and Parameter Helpers -/

section Helpers

private lemma max_one_rpow_eq {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) :
    max 1 (x ^ p) = max 1 x ^ p := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, Real.one_rpow, max_eq_left (Real.rpow_le_one hx.le h hp)]
  · rw [max_eq_right h, max_eq_right (Real.one_le_rpow h hp)]

private lemma inv_max_one_inv {u : ℝ} (hu : 0 < u) : (max 1 u⁻¹)⁻¹ = min 1 u := by
  rcases le_total u 1 with h | h
  · rw [max_eq_right ((one_le_inv₀ hu).mpr h), inv_inv, min_eq_right h]
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), inv_one, min_eq_left h]

private lemma max_one_log_two_eq : max 1 (Real.log (1 + (1 : ℝ))) = 1 := by
  norm_num; exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) |>.le

private lemma rpow_mono_of_one_le {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha : a₁ ≤ a₂)
    (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) : a₁ ^ p₁ ≤ a₂ ^ p₂ :=
  (Real.rpow_le_rpow_of_exponent_le ha₁ hp).trans
    (Real.rpow_le_rpow (zero_le_one.trans ha₁) ha (hp₁.trans hp))

private lemma exp_quasi_mul_eq {u d : ℝ} (hu : 0 < u) (hd : 0 < d) (p : ℝ) :
    Real.exp (p * (1 + Real.log u) * (1 + Real.log d)) =
      Real.exp p * u ^ (p * (1 + Real.log d)) * d ^ p := by
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hd, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma sInf_image_Ioi_eq_of_ge {f : ℝ → ℝ} {c : ℝ}
    (hc : ∀ x : ℝ, 0 < x → c ≤ f x) (hx1 : f 1 = c) : sInf (f '' Set.Ioi 0) = c :=
  le_antisymm (csInf_le ⟨c, by rintro _ ⟨x, hx, rfl⟩; exact hc x hx⟩ ⟨1, zero_lt_one, hx1⟩)
    (le_csInf ⟨f 1, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx))

private lemma sInf_image_mul_const {f : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hs : s.Nonempty) (hf : BddBelow (f '' s)) (hc : 0 ≤ c) :
    sInf ((fun x ↦ f x * c) '' s) = sInf (f '' s) * c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [mul_zero]; rcases hs with ⟨x₀, hx₀⟩
    rw [show ((fun _ : ℝ ↦ (0 : ℝ)) '' s) = {0} from Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨_, _, rfl⟩; rfl⟩, csInf_singleton]
  · refine le_antisymm ?_ (le_csInf (hs.image _) (by
      rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_right (csInf_le hf ⟨x, hx, rfl⟩) hc))
    rw [← div_le_iff₀ hc_pos]; refine le_csInf (hs.image f) (by
      rintro _ ⟨x, hx, rfl⟩; rw [div_le_iff₀ hc_pos]; obtain ⟨m, hm⟩ := hf
      exact csInf_le ⟨m * c, by
        rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_right (hm ⟨y, hy, rfl⟩) hc⟩ ⟨x, hx, rfl⟩)

private def vec2 (p q : ℝ) : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then p else q
private lemma vec2_zero (p q : ℝ) : vec2 p q 0 = p := rfl
private lemma vec2_one (p q : ℝ) : vec2 p q 1 = q := rfl
private lemma vec2_eta (p : Fin 2 → ℝ) : vec2 (p 0) (p 1) = p := by ext j; fin_cases j <;> rfl
private lemma fin1_eta (p : Fin 1 → ℝ) : (fun _ : Fin 1 ↦ p 0) = p := by ext j; fin_cases j; rfl
private lemma TZero_one_eq (T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    TZero (s := 1) T d p = sInf ((fun x ↦ T x d p) '' Set.Ioi 0) := TZero_def (s := 1) T d p
private lemma TZero_two_eq (T : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ) (d : ℕ+) (p : Fin 2 → ℝ) :
    TZero (s := 2) T d p = sInf ((fun x ↦ T x d p) '' Set.Ioi 0) := TZero_def (s := 2) T d p
private lemma paramNonneg_fin1_iff (p : Fin 1 → ℝ) : paramNonneg (s := 1) p ↔ 0 ≤ p 0 :=
  (paramNonneg_def (s := 1) p).trans Fin.forall_fin_one
private lemma paramNonneg_fin2_iff (p : Fin 2 → ℝ) :
    paramNonneg (s := 2) p ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 :=
  (paramNonneg_def (s := 2) p).trans Fin.forall_fin_two
private lemma paramLt_fin1_iff (p₁ p₂ : Fin 1 → ℝ) : paramLt (s := 1) p₁ p₂ ↔ p₁ 0 < p₂ 0 :=
  (paramLt_def (s := 1) p₁ p₂).trans Fin.forall_fin_one
private lemma paramLt_fin2_iff (p₁ p₂ : Fin 2 → ℝ) :
    paramLt (s := 2) p₁ p₂ ↔ p₁ 0 < p₂ 0 ∧ p₁ 1 < p₂ 1 :=
  (paramLt_def (s := 2) p₁ p₂).trans Fin.forall_fin_two
private lemma paramLe_fin1_iff (p₁ p₂ : Fin 1 → ℝ) : paramLe (s := 1) p₁ p₂ ↔ p₁ 0 ≤ p₂ 0 :=
  (paramLe_def (s := 1) p₁ p₂).trans Fin.forall_fin_one
private lemma paramLe_fin2_iff (p₁ p₂ : Fin 2 → ℝ) :
    paramLe (s := 2) p₁ p₂ ↔ p₁ 0 ≤ p₂ 0 ∧ p₁ 1 ≤ p₂ 1 :=
  (paramLe_def (s := 2) p₁ p₂).trans Fin.forall_fin_two

private lemma tailSummable_const_mul {f : ℕ+ → ℝ} {c : ℝ} (hc : c ≠ 0) {N : ℕ} :
    TailSummable (fun i ↦ c * f i) N ↔ TailSummable f N := by
  rw [tailSummable_def, tailSummable_def, show (fun i : ℕ+ ↦ if N ≤ (i : ℕ) then c * f i else 0) =
    fun i : ℕ+ ↦ c * (if N ≤ (i : ℕ) then f i else 0) by ext i; split_ifs <;> simp]
  exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hc] using h.mul_left c⁻¹, fun h ↦ h.mul_left c⟩

private lemma tailSum_const_mul (f : ℕ+ → ℝ) (c : ℝ) (N : ℕ) :
    tailSum (fun i ↦ c * f i) N = c * tailSum f N := by
  rw [tailSum_def, tailSum_def, show (fun i : ℕ+ ↦ if N ≤ (i : ℕ) then c * f i else 0) =
    fun i : ℕ+ ↦ c * (if N ≤ (i : ℕ) then f i else 0) by ext i; split_ifs <;> simp, tsum_mul_left]

private lemma bddAbove_range_const_mul {α : Type*} {f : α → ℝ} {c : ℝ} (hc : 0 < c) :
    BddAbove (Set.range fun d ↦ c * f d) ↔ BddAbove (Set.range f) :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨M / c, fun _ ⟨d, h⟩ ↦
      h ▸ (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (hM ⟨d, rfl⟩))⟩,
   fun ⟨M, hM⟩ ↦ ⟨c * M, fun _ ⟨d, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (hM ⟨d, rfl⟩) hc.le⟩⟩

private lemma exists_pos_ceil_mul_const {c : ℝ} (hc : 0 < c) (g : ℕ+ → ℝ) (P : (ℕ+ → ℕ) → Prop) :
    (∃ L > (0 : ℝ), P (fun d ↦ Nat.ceil (L * (c * g d)))) ↔
      ∃ L > (0 : ℝ), P (fun d ↦ Nat.ceil (L * g d)) := by
  refine ⟨fun ⟨L, hL, hP⟩ ↦ ⟨L * c, mul_pos hL hc, by simpa only [mul_assoc] using hP⟩,
    fun ⟨L, hL, hP⟩ ↦ ⟨L / c, div_pos hL hc, ?_⟩⟩
  rwa [show (fun d : ℕ+ ↦ Nat.ceil ((L / c) * (c * g d))) = fun d : ℕ+ ↦ Nat.ceil (L * g d) by
    ext d; congr 1; field_simp [hc.ne']]

private lemma mk_isTractabilityFun₁ {T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ}
    (hpos : ∀ {x : ℝ} {d : ℕ+} {p : Fin 1 → ℝ}, 0 < x → (∀ j, 0 ≤ p j) → 0 < T x d p)
    (hmono : ∀ {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin 1 → ℝ}, 0 < x₁ → x₁ ≤ x₂ → d₁ ≤ d₂ →
      (∀ j, 0 ≤ p₁ j) → (∀ j, p₁ j ≤ p₂ j) → T x₁ d₁ p₁ ≤ T x₂ d₂ p₂)
    (ht0 : 0 < TZero (s := 1) T 1 (0 : Fin 1 → ℝ)) (hlim : ∀ (d : ℕ+) (p : Fin 1 → ℝ),
      (∀ j, 0 < p j) → Tendsto (fun x ↦ T x d p) atTop atTop)
    (hrc : ∀ (d : ℕ+) (p : Fin 1 → ℝ) (x : ℝ), (∀ j, 0 ≤ p j) → 0 < x →
      ContinuousWithinAt (fun t ↦ T t d p) (Set.Ici x) x)
    (hpow : ∀ (p : Fin 1 → ℝ) (τ : ℝ), (∀ j, 0 ≤ p j) → 1 ≤ τ →
      ∃ K > 0, ∀ (x : ℝ) (d : ℕ+), 0 < x → T x d p ^ τ ≤ K * T x d (τ • p)) :
    IsTractabilityFun (s := 1) T :=
  ⟨⟨fun hx hp ↦ hpos hx hp, fun hx₁ hx hd hp₁ hp ↦ hmono hx₁ hx hd hp₁ hp, ht0, hlim, hrc⟩, hpow⟩

private lemma mk_isTractabilityFun₂ {T : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ}
    (hpos : ∀ {x : ℝ} {d : ℕ+} {p : Fin 2 → ℝ}, 0 < x → (∀ j, 0 ≤ p j) → 0 < T x d p)
    (hmono : ∀ {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin 2 → ℝ}, 0 < x₁ → x₁ ≤ x₂ → d₁ ≤ d₂ →
      (∀ j, 0 ≤ p₁ j) → (∀ j, p₁ j ≤ p₂ j) → T x₁ d₁ p₁ ≤ T x₂ d₂ p₂)
    (ht0 : 0 < TZero (s := 2) T 1 (0 : Fin 2 → ℝ)) (hlim : ∀ (d : ℕ+) (p : Fin 2 → ℝ),
      (∀ j, 0 < p j) → Tendsto (fun x ↦ T x d p) atTop atTop)
    (hrc : ∀ (d : ℕ+) (p : Fin 2 → ℝ) (x : ℝ), (∀ j, 0 ≤ p j) → 0 < x →
      ContinuousWithinAt (fun t ↦ T t d p) (Set.Ici x) x)
    (hpow : ∀ (p : Fin 2 → ℝ) (τ : ℝ), (∀ j, 0 ≤ p j) → 1 ≤ τ →
      ∃ K > 0, ∀ (x : ℝ) (d : ℕ+), 0 < x → T x d p ^ τ ≤ K * T x d (τ • p)) :
    IsTractabilityFun (s := 2) T :=
  ⟨⟨fun hx hp ↦ hpos hx hp, fun hx₁ hx hd hp₁ hp ↦ hmono hx₁ hx hd hp₁ hp, ht0, hlim, hrc⟩, hpow⟩

private lemma isTractabilityFun_of_two {T₂ : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ}
    (hT₂ : IsTractabilityFun (s := 2) T₂) {T₁ : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ}
    (hEq : ∀ x d (p : Fin 1 → ℝ), T₁ x d p = T₂ x 1 (vec2 (p 0) 0))
    (hlim : ∀ (d : ℕ+) (p : Fin 1 → ℝ), (∀ j, 0 < p j) →
      Tendsto (fun x ↦ T₁ x d p) atTop atTop) : IsTractabilityFun (s := 1) T₁ := by
  refine mk_isTractabilityFun₁ (fun {x d p} hx hp ↦ ?_)
    (fun {x₁ x₂ d₁ d₂ p₁ p₂} hx₁ hx _ hp₁ hp ↦ ?_) ?_ hlim
    (fun d p x hp hx ↦ ?_) (fun p τ hp hτ ↦ ?_)
  · rw [hEq]
    exact hT₂.pos hx ((paramNonneg_def _).mp ((paramNonneg_fin2_iff _).mpr ⟨hp 0, le_rfl⟩))
  · rw [hEq, hEq]; exact hT₂.mono hx₁ hx le_rfl ((paramNonneg_def _).mp
      ((paramNonneg_fin2_iff _).mpr ⟨hp₁ 0, le_rfl⟩)) (Fin.forall_fin_two.mpr ⟨hp 0, le_rfl⟩)
  · have ht0 : TZero (s := 1) T₁ 1 (0 : Fin 1 → ℝ) = TZero (s := 2) T₂ 1 (0 : Fin 2 → ℝ) := by
      rw [TZero_one_eq, TZero_two_eq]; congr 1; ext y; simp only [Set.mem_image, Set.mem_Ioi]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      rw [hEq, show vec2 ((0 : Fin 1 → ℝ) 0) 0 = 0 by ext j; fin_cases j <;> rfl]
    rw [ht0]; exact hT₂.tZero_pos
  · rw [show (fun t ↦ T₁ t d p) = fun t ↦ T₂ t 1 (vec2 (p 0) 0) from funext fun t ↦ hEq t d p]
    exact hT₂.rightContinuous 1 _ x
      ((paramNonneg_def _).mp ((paramNonneg_fin2_iff _).mpr ⟨hp 0, le_rfl⟩)) hx
  · obtain ⟨K, hK, hpow⟩ := hT₂.pow_le (vec2 (p 0) 0) τ
      ((paramNonneg_def _).mp ((paramNonneg_fin2_iff _).mpr ⟨hp 0, le_rfl⟩)) hτ
    refine ⟨K, hK, fun x d hx ↦ ?_⟩; rw [hEq, hEq]
    have hsmul : vec2 ((τ • p) 0) 0 = τ • vec2 (p 0) 0 := by
      ext j; fin_cases j <;> simp [vec2_zero, vec2_one]
    rw [hsmul]; exact hpow x 1 hx

private lemma isTractabilityFun_rpow_prod {T : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ} {B : ℝ → ℝ}
    (hEq : ∀ {x : ℝ} {d : ℕ+} {p : Fin 2 → ℝ},
      0 < x → 0 ≤ p 0 → T x d p = B x ^ p 0 * (d : ℝ) ^ p 1)
    (hB1 : ∀ x : ℝ, 0 < x → 1 ≤ B x) (hB_at1 : B 1 = 1)
    (hB_mono : MonotoneOn B (Set.Ioi 0)) (hB_lim : Tendsto B atTop atTop)
    (hB_rc : ∀ x : ℝ, 0 < x → ContinuousWithinAt B (Set.Ici x) x) :
    IsTractabilityFun (s := 2) T := by
  refine mk_isTractabilityFun₂ (fun {x d p} hx hp ↦ ?_)
    (fun {x₁ x₂ d₁ d₂ p₁ p₂} hx₁ hx hd hp₁ hp ↦ ?_) ?_ (fun d p hp ↦ ?_)
    (fun d p x hp hx ↦ ?_) (fun p τ hp hτ ↦ ?_)
  · rw [hEq hx (hp 0)]; exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hB1 x hx)) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) _)
  · have hx₂ : 0 < x₂ := hx₁.trans_le hx; rw [hEq hx₁ (hp₁ 0), hEq hx₂ ((hp₁ 0).trans (hp 0))]
    exact mul_le_mul (rpow_mono_of_one_le (hB1 x₁ hx₁) (hB_mono hx₁ hx₂ hx) (hp₁ 0) (hp 0))
      (rpow_mono_of_one_le (by exact_mod_cast Nat.succ_le_of_lt d₁.pos) (by exact_mod_cast hd)
        (hp₁ 1) (hp 1)) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d₁.pos) _).le
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hB1 x₂ hx₂)) _).le
  · rw [show TZero (s := 2) T 1 (0 : Fin 2 → ℝ) = 1 by
      rw [TZero_two_eq]; exact sInf_image_Ioi_eq_of_ge (fun x hx ↦ by rw [hEq hx le_rfl]; simp)
        (by rw [hEq zero_lt_one le_rfl, hB_at1]; simp)]; exact zero_lt_one
  · have hpow : Tendsto (fun x : ℝ ↦ B x ^ p 0 * (d : ℝ) ^ p 1) atTop atTop :=
      ((tendsto_rpow_atTop (hp 0)).comp hB_lim).atTop_mul_const
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) (p 1))
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; exact (hEq hx (hp 0).le).symm
  · have hrc : ContinuousWithinAt (fun t : ℝ ↦ B t ^ p 0 * (d : ℝ) ^ p 1) (Set.Ici x) x :=
      ((hB_rc x hx).rpow_const (Or.inl (zero_lt_one.trans_le (hB1 x hx)).ne')).mul_const _
    refine hrc.congr_of_eventuallyEq ?_ (hEq hx (hp 0))
    filter_upwards [self_mem_nhdsWithin] with t ht; exact hEq (hx.trans_le ht) (hp 0)
  · refine ⟨1, zero_lt_one, fun x d hx ↦ ?_⟩
    rw [one_mul, hEq hx (hp 0), hEq hx (mul_nonneg (zero_le_one.trans hτ) (hp 0)),
      Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans (hB1 x hx)) _)
        (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← Real.rpow_mul (zero_le_one.trans (hB1 x hx)), ← Real.rpow_mul (Nat.cast_nonneg d),
      show (τ • p) 0 = p 0 * τ by simp [Pi.smul_apply, smul_eq_mul, mul_comm],
      show (τ • p) 1 = p 1 * τ by simp [Pi.smul_apply, smul_eq_mul, mul_comm]]

private lemma exists_fin2_iff {P : (Fin 2 → ℝ) → Prop} (Q : ℝ → ℝ → Prop)
    (hQ : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (P (vec2 p q) ↔ Q p q))
    (hnn : ∀ pVec, P pVec → paramNonneg (s := 2) pVec) :
    (∃ pVec, P pVec) ↔ ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), Q p q :=
  ⟨fun ⟨pVec, hpVec⟩ ↦ let h01 := (paramNonneg_fin2_iff pVec).mp (hnn pVec hpVec)
      ⟨pVec 0, h01.1, pVec 1, h01.2, (hQ (pVec 0) (pVec 1) h01.1 h01.2).mp (by rwa [vec2_eta])⟩,
   fun ⟨p, hp, q, hq, hQpq⟩ ↦ ⟨vec2 p q, (hQ p q hp hq).mpr hQpq⟩⟩

private lemma exists_fin1_iff {P : (Fin 1 → ℝ) → Prop} (Q : ℝ → Prop)
    (hQ : ∀ p : ℝ, 0 ≤ p → (P (fun _ : Fin 1 ↦ p) ↔ Q p))
    (hnn : ∀ pVec, P pVec → paramNonneg (s := 1) pVec) :
    (∃ pVec, P pVec) ↔ ∃ p ≥ (0 : ℝ), Q p :=
  ⟨fun ⟨pVec, hpVec⟩ ↦ let hp0 := (paramNonneg_fin1_iff pVec).mp (hnn pVec hpVec)
      ⟨pVec 0, hp0, (hQ (pVec 0) hp0).mp (by rwa [fin1_eta])⟩,
   fun ⟨p, hp, hQp⟩ ↦ ⟨fun _ : Fin 1 ↦ p, (hQ p hp).mpr hQp⟩⟩

section SolHelpers

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

private lemma tractSumCond_one_iff (sol : ∀ d : ℕ+, F d →L[𝕜] G d)
    (T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ) (p : Fin 1 → ℝ) :
    TractSumCond (s := 1) sol T p ↔ paramNonneg (s := 1) p ∧ ∃ L > (0 : ℝ),
      (∀ d : ℕ+, TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
        (Nat.ceil (L * TZero (s := 1) T d p))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
        (Nat.ceil (L * TZero (s := 1) T d p))) := tractSumCond_def (s := 1) sol T p

private lemma tractSumCond_two_iff (sol : ∀ d : ℕ+, F d →L[𝕜] G d)
    (T : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    TractSumCond (s := 2) sol T p ↔ paramNonneg (s := 2) p ∧ ∃ L > (0 : ℝ),
      (∀ d : ℕ+, TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
        (Nat.ceil (L * TZero (s := 2) T d p))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
        (Nat.ceil (L * TZero (s := 2) T d p))) := tractSumCond_def (s := 2) sol T p

private lemma strongTractSumCond_one_iff (sol : ∀ d : ℕ+, F d →L[𝕜] G d)
    (T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ) (p : Fin 1 → ℝ) :
    StrongTractSumCond (s := 1) sol T p ↔ paramNonneg (s := 1) p ∧ ∃ L : ℕ+,
      (∀ d : ℕ+, TailSummable (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L) :=
  strongTractSumCond_def (s := 1) sol T p

private lemma tractSumCond_rpow_prod_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {T : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ} (g : ℝ → ℕ+ → ℕ+ → ℝ)
    (hTz : ∀ d (p q : ℝ), 0 ≤ p → 0 ≤ q → TZero (s := 2) T d (vec2 p q) = (d : ℝ) ^ q)
    (hterm : ∀ (p q : ℝ) (d i : ℕ+), 0 ≤ p → 0 ≤ q →
      (T (singVal sol d i)⁻¹ d (vec2 p q))⁻¹ = (d : ℝ) ^ (-q) * g p d i)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TractSumCond (s := 2) sol T (vec2 p q) ↔ ∃ L > (0 : ℝ),
      (∀ d : ℕ+, TailSummable (g p d) (Nat.ceil (L * (d : ℝ) ^ q))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        (d : ℝ) ^ (-q) * tailSum (g p d) (Nat.ceil (L * (d : ℝ) ^ q))) := by
  rw [tractSumCond_two_iff]
  have hterm' : ∀ d : ℕ+, (fun i : ℕ+ ↦ (T (singVal sol d i)⁻¹ d (vec2 p q))⁻¹) =
      fun i : ℕ+ ↦ (d : ℝ) ^ (-q) * g p d i := fun d ↦ funext fun i ↦ hterm p q d i hp hq
  simp only [(paramNonneg_fin2_iff (vec2 p q)).mpr ⟨hp, hq⟩, true_and, fun d ↦ hTz d p q hp hq]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ and_congr (forall_congr' fun d ↦ ?_) ?_
  · rw [hterm' d]
    exact tailSummable_const_mul (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) (-q)).ne'
  · simp_rw [hterm', tailSum_const_mul]

private lemma strongTractSumCond_rpow_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ} (g : ℝ → ℕ+ → ℕ+ → ℝ)
    (hterm : ∀ (p : ℝ) (d i : ℕ+), 0 ≤ p →
      (T (singVal sol d i)⁻¹ 1 (fun _ : Fin 1 ↦ p))⁻¹ = g p d i) {p : ℝ} (hp : 0 ≤ p) :
    StrongTractSumCond (s := 1) sol T (fun _ : Fin 1 ↦ p) ↔ ∃ L : ℕ+,
      (∀ d : ℕ+, TailSummable (g p d) L) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ tailSum (g p d) L) := by
  rw [strongTractSumCond_one_iff]
  have hterm' : ∀ d : ℕ+, (fun i : ℕ+ ↦ (T (singVal sol d i)⁻¹ 1 (fun _ : Fin 1 ↦ p))⁻¹) = g p d :=
    fun d ↦ funext fun i ↦ hterm p d i hp
  simp only [(paramNonneg_fin1_iff (fun _ : Fin 1 ↦ p)).mpr hp, true_and]
  refine exists_congr fun L ↦ ?_; simp_rw [hterm']

private lemma tractableClosure_fin2_eq {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {T : ℝ → ℕ+ → (Fin 2 → ℝ) → ℝ} (hT : IsTractabilityFun (s := 2) T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) (Q : ℝ → ℝ → Prop)
    (hQ : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (TractSumCond (s := 2) sol T (vec2 p q) ↔ Q p q)) :
    tractableClosure (s := 2) sol T =
      {pStar : Fin 2 → ℝ | 0 ≤ pStar 0 ∧ 0 ≤ pStar 1 ∧ ∀ p > pStar 0, ∀ q > pStar 1, Q p q} := by
  rw [tractableClosure_eq hT hcomp hpos]; refine Set.ext fun pStar : Fin 2 → ℝ ↦ ?_
  rw [tractSumClosure_def (s := 2) sol T pStar]
  change (paramNonneg (s := 2) pStar ∧ _) ↔
    pStar ∈ {pStar : Fin 2 → ℝ | 0 ≤ pStar 0 ∧ 0 ≤ pStar 1 ∧ ∀ p > pStar 0, ∀ q > pStar 1, Q p q}
  rw [Set.mem_ofPred_eq, paramNonneg_fin2_iff]
  refine ⟨fun ⟨⟨hp0, hp1⟩, hcond⟩ ↦ ⟨hp0, hp1, fun p hp q hq ↦
      (hQ p q (hp0.trans hp.le) (hp1.trans hq.le)).mp
        (hcond (vec2 p q) ((paramLt_fin2_iff _ _).mpr ⟨hp, hq⟩))⟩,
    fun ⟨hp0, hp1, hQall⟩ ↦ ⟨⟨hp0, hp1⟩, fun pVec hlt ↦ ?_⟩⟩
  let p₀ : ℝ := pVec 0; let q₀ : ℝ := pVec 1
  have hpVec' : vec2 p₀ q₀ = pVec := vec2_eta pVec
  have hlt' : paramLt (s := 2) pStar (vec2 p₀ q₀) := hpVec'.symm ▸ hlt
  rw [paramLt_fin2_iff] at hlt'
  have hcond :=
    (hQ p₀ q₀ (hp0.trans hlt'.1.le) (hp1.trans hlt'.2.le)).mpr (hQall p₀ hlt'.1 q₀ hlt'.2)
  rwa [hpVec'] at hcond

private lemma stronglyTractable_opt_sInf_eq {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ} (hT : IsTractabilityFun (s := 1) T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (htract : ∃ p, IsStronglyTractable (s := 1) sol T p) (P : ℝ → Prop)
    (hP : ∀ p : ℝ, (0 ≤ p ∧ StrongTractSumCond (s := 1) sol T (fun _ : Fin 1 ↦ p)) ↔ P p) :
    optParams (stronglyTractableClosure (s := 1) sol T) =
      {fun _ : Fin 1 ↦ sInf {p : ℝ | P p}} := by
  let S : Set ℝ := {p : ℝ | 0 ≤ p ∧ StrongTractSumCond (s := 1) sol T (fun _ : Fin 1 ↦ p)}
  have hSP : S = {p : ℝ | P p} := Set.ext fun p ↦ hP p
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp⟩ := htract
    have hcond := strongTractSumCond_smul_of_isStronglyTractable hT hcomp hpos one_lt_two hp
    have hnn : 0 ≤ ((2 : ℝ) • p) 0 := (paramNonneg_fin1_iff ((2 : ℝ) • p)).mp
      ((strongTractSumCond_one_iff sol T _).mp hcond).1
    exact ⟨((2 : ℝ) • p) 0, hnn, (fin1_eta ((2 : ℝ) • p)).symm ▸ hcond⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hp ↦ hp.1⟩; let pOpt : ℝ := sInf S
  have hpOpt_lt_cond : ∀ p : ℝ, pOpt < p →
      StrongTractSumCond (s := 1) sol T (fun _ : Fin 1 ↦ p) := by
    intro p hlt; obtain ⟨q, hqS, hq_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    have hq_str : IsStronglyTractable (s := 1) sol T (fun _ : Fin 1 ↦ q) :=
      isStronglyTractable_of_strongTractSumCond hT.toIsBaseTractabilityFun hcomp hpos hqS.2
    set r : ℝ := (q + p) / 2; have hr_pos : 0 < r := by dsimp [r]; linarith [hqS.1]
    have hsmul := strongTractSumCond_smul_of_isStronglyTractable hT hcomp hpos (τ := p / r)
      ((one_lt_div hr_pos).mpr (by dsimp [r]; linarith))
      (hq_str.mono hT.toIsBaseTractabilityFun
        ((paramLe_fin1_iff (fun _ : Fin 1 ↦ q) (fun _ : Fin 1 ↦ r)).mpr (by dsimp [r]; linarith)))
    exact (show (p / r) • (fun _ : Fin 1 ↦ r) = fun _ : Fin 1 ↦ p by
      ext j; simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hr_pos.ne']) ▸ hsmul
  have hpOpt_mem : (fun _ : Fin 1 ↦ pOpt) ∈ stronglyTractableClosure (s := 1) sol T := by
    rw [stronglyTractableClosure_eq hT hcomp hpos]
    exact (stronglyTractSumClosure_def (s := 1) sol T (fun _ : Fin 1 ↦ pOpt)).mpr
      ⟨(paramNonneg_fin1_iff (fun _ : Fin 1 ↦ pOpt)).mpr (Real.sInf_nonneg fun _ hp ↦ hp.1),
       fun p hlt ↦ by rw [← fin1_eta p]; exact hpOpt_lt_cond (p 0) ((paramLt_fin1_iff _ _).mp hlt)⟩
  have hle_of_mem : ∀ pStar : Fin 1 → ℝ,
      pStar ∈ stronglyTractableClosure (s := 1) sol T → pOpt ≤ pStar 0 := by
    intro pStar hpStar
    obtain ⟨hpStar_nn, hpStar_fn⟩ := (stronglyTractableClosure_def (s := 1) sol T pStar).mp hpStar
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpStar0 : 0 ≤ pStar 0 := (paramNonneg_fin1_iff pStar).mp hpStar_nn
    set r : ℝ := pStar 0 + ε / 2; have hr_pos : 0 < r := by dsimp [r]; linarith
    have hhalf_str : IsStronglyTractable (s := 1) sol T (fun _ : Fin 1 ↦ r) :=
      hpStar_fn (fun _ : Fin 1 ↦ r)
        ((paramLt_fin1_iff pStar (fun _ : Fin 1 ↦ r)).mpr (by dsimp [r]; linarith))
    have hcond := strongTractSumCond_smul_of_isStronglyTractable hT hcomp hpos
      (τ := (pStar 0 + ε) / r) ((one_lt_div hr_pos).mpr (by dsimp [r]; linarith)) hhalf_str
    exact csInf_le hS_bdd ⟨by linarith,
      (show ((pStar 0 + ε) / r) • (fun _ : Fin 1 ↦ r) = fun _ : Fin 1 ↦ pStar 0 + ε by
        ext j; simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hr_pos.ne']) ▸ hcond⟩
  rw [← hSP]; refine Set.ext fun pStar : Fin 1 → ℝ ↦ ?_
  rw [optParams_def (s := 1) (stronglyTractableClosure (s := 1) sol T) pStar]
  change (pStar ∈ stronglyTractableClosure (s := 1) sol T ∧ _) ↔ pStar = (fun _ : Fin 1 ↦ pOpt)
  refine ⟨fun ⟨hpStar_mem, hpStar_min⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨hpOpt_mem, fun q hq_mem hq_ne hq_le ↦ hq_ne ?_⟩⟩
  · by_contra hne; exact hpStar_min (fun _ : Fin 1 ↦ pOpt) hpOpt_mem (fun h ↦ hne h.symm)
      ((paramLe_fin1_iff (fun _ : Fin 1 ↦ pOpt) pStar).mpr (hle_of_mem pStar hpStar_mem))
  · have hq_eq : q 0 = pOpt := le_antisymm
      ((paramLe_fin1_iff q (fun _ : Fin 1 ↦ pOpt)).mp hq_le) (hle_of_mem q hq_mem)
    ext j; fin_cases j; exact hq_eq

end SolHelpers

end Helpers

/-! ### 1. Example 1: Algebraic (Strong) Polynomial Tractability -/

section Example1

/-- Algebraic polynomial tractability function `T(x, d, (p, q)) = max 1 (x ^ p) * d ^ q`. -/
noncomputable def algPolyTractFun (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) : ℝ :=
  max 1 (x ^ p 0) * (d : ℝ) ^ p 1

/-- Definitional formula for `algPolyTractFun`. -/
theorem algPolyTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) :
    algPolyTractFun x d p = max 1 (x ^ p 0) * (d : ℝ) ^ p 1 := by rw [algPolyTractFun]

/-- Small-error infimum limit `TZero algPolyTractFun d p = d ^ p₁`. -/
theorem TZero_algPolyTractFun (d : ℕ+) (p : Fin 2 → ℝ) :
    TZero (s := 2) algPolyTractFun d p = (d : ℝ) ^ p 1 := by
  rw [TZero_two_eq]; exact sInf_image_Ioi_eq_of_ge (fun x _ ↦ by
    rw [algPolyTractFun_def]; exact le_mul_of_one_le_left
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) _).le (le_max_left _ _))
    (by rw [algPolyTractFun_def, Real.one_rpow, max_self, one_mul])

/-- `algPolyTractFun` satisfies `IsTractabilityFun`. -/
theorem isTractabilityFun_algPolyTractFun : IsTractabilityFun (s := 2) algPolyTractFun :=
  isTractabilityFun_rpow_prod (B := fun x ↦ max 1 x)
    (fun hx hp ↦ by rw [algPolyTractFun_def, max_one_rpow_eq hx hp])
    (fun x _ ↦ le_max_left 1 x) (max_self 1) (fun _ _ _ _ hle ↦ max_le_max_left 1 hle)
    (tendsto_atTop_mono (fun x ↦ le_max_right 1 x) tendsto_id)
    (fun x _ ↦ ((continuous_const.max continuous_id).continuousAt :
      ContinuousAt (fun t : ℝ ↦ max 1 t) x).continuousWithinAt)

/-- Algebraic strong polynomial tractability function `T(x, d, p) = max 1 (x ^ p)`. -/
noncomputable def algStrongPolyTractFun (x : ℝ) (_d : ℕ+) (p : Fin 1 → ℝ) : ℝ := max 1 (x ^ p 0)

/-- Definitional formula for `algStrongPolyTractFun`. -/
theorem algStrongPolyTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    algStrongPolyTractFun x d p = max 1 (x ^ p 0) := by rw [algStrongPolyTractFun]

/-- Small-error infimum limit `TZero algStrongPolyTractFun d p = 1`. -/
theorem TZero_algStrongPolyTractFun (d : ℕ+) (p : Fin 1 → ℝ) :
    TZero (s := 1) algStrongPolyTractFun d p = 1 := by
  rw [TZero_one_eq]; exact sInf_image_Ioi_eq_of_ge
    (fun x _ ↦ by rw [algStrongPolyTractFun_def]; exact le_max_left _ _)
    (by rw [algStrongPolyTractFun_def, Real.one_rpow, max_self])

/-- `algStrongPolyTractFun` satisfies `IsTractabilityFun`. -/
theorem isTractabilityFun_algStrongPolyTractFun :
    IsTractabilityFun (s := 1) algStrongPolyTractFun := by
  refine isTractabilityFun_of_two isTractabilityFun_algPolyTractFun (fun x d p ↦ by
    rw [algStrongPolyTractFun_def, algPolyTractFun_def, vec2_zero, vec2_one, Real.rpow_zero,
      mul_one]) (fun d p hp ↦ ?_)
  simp_rw [algStrongPolyTractFun_def]; refine (tendsto_rpow_atTop (hp 0)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [max_eq_right (Real.one_le_rpow hx (hp 0).le)]

section Example1Sol

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

private lemma tractSumCond_algPolyTractFun_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TractSumCond (s := 2) sol algPolyTractFun (vec2 p q) ↔ ∃ L > (0 : ℝ),
      (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p)) (Nat.ceil (L * (d : ℝ) ^ q))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-q) *
        tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) (Nat.ceil (L * (d : ℝ) ^ q))) :=
  tractSumCond_rpow_prod_iff (fun p d i ↦ min 1 (singVal sol d i ^ p))
    (fun d p q _ _ ↦ by rw [TZero_algPolyTractFun, vec2_one]) (fun p q d i _ _ ↦ by
      have hlam_pos : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr (hpos d) i
      rw [algPolyTractFun_def, vec2_zero, vec2_one, Real.inv_rpow hlam_pos.le, mul_inv,
        inv_max_one_inv (Real.rpow_pos_of_pos hlam_pos p),
        Real.rpow_neg (Nat.cast_nonneg d), mul_comm]) hp hq

/-- Characterization of algebraic polynomial tractability. -/
theorem exists_isTractable_algPolyTractFun_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 2) sol algPolyTractFun p) ↔
      ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p))
          (Nat.ceil (L * (d : ℝ) ^ q))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-q) *
          tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) (Nat.ceil (L * (d : ℝ) ^ q))) :=
  (exists_isTractable_iff isTractabilityFun_algPolyTractFun hcomp hpos).trans
    (exists_fin2_iff _ (fun _ _ hp hq ↦ tractSumCond_algPolyTractFun_iff hpos hp hq)
      fun _ hpVec ↦ ((tractSumCond_two_iff _ _ _).mp hpVec).1)

/-- Characterization of the algebraic polynomial tractability parameter closure. -/
theorem algPolyTractableClosure_eq
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    tractableClosure (s := 2) sol algPolyTractFun =
      {pStar : Fin 2 → ℝ | 0 ≤ pStar 0 ∧ 0 ≤ pStar 1 ∧
        ∀ p > pStar 0, ∀ q > pStar 1, ∃ L > (0 : ℝ),
          (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p))
            (Nat.ceil (L * (d : ℝ) ^ q))) ∧
          BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-q) *
            tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) (Nat.ceil (L * (d : ℝ) ^ q)))} :=
  tractableClosure_fin2_eq isTractabilityFun_algPolyTractFun hcomp hpos _
    fun _ _ hp hq ↦ tractSumCond_algPolyTractFun_iff hpos hp hq

/-- Characterization of the Pareto-optimal parameter set for algebraic polynomial tractability. -/
theorem optAlgPolyTractableParams_eq
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    optParams (tractableClosure (s := 2) sol algPolyTractFun) =
      optParams (s := 2) {pStar : Fin 2 → ℝ | 0 ≤ pStar 0 ∧ 0 ≤ pStar 1 ∧
        ∀ p > pStar 0, ∀ q > pStar 1, ∃ L > (0 : ℝ),
          (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p))
            (Nat.ceil (L * (d : ℝ) ^ q))) ∧
          BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-q) *
            tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) (Nat.ceil (L * (d : ℝ) ^ q)))} :=
  congrArg (optParams (s := 2)) (algPolyTractableClosure_eq hcomp hpos)

private lemma strongTractSumCond_algStrongPolyTractFun_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) {p : ℝ} (hp : 0 ≤ p) :
    StrongTractSumCond (s := 1) sol algStrongPolyTractFun (fun _ : Fin 1 ↦ p) ↔ ∃ L : ℕ+,
      (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p)) L) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) L) :=
  strongTractSumCond_rpow_iff (fun p d i ↦ min 1 (singVal sol d i ^ p)) (fun p d i _ ↦ by
    have hlam_pos : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr (hpos d) i
    rw [algStrongPolyTractFun_def, Real.inv_rpow hlam_pos.le,
      inv_max_one_inv (Real.rpow_pos_of_pos hlam_pos p)]) hp

/-- Characterization of algebraic strong polynomial tractability. -/
theorem exists_isStronglyTractable_algStrongPolyTractFun_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsStronglyTractable (s := 1) sol algStrongPolyTractFun p) ↔
      ∃ p ≥ (0 : ℝ), ∃ L : ℕ+,
        (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p)) L) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) L) :=
  (exists_isStronglyTractable_iff isTractabilityFun_algStrongPolyTractFun hcomp hpos).trans
    (exists_fin1_iff _ (fun _ hp ↦ strongTractSumCond_algStrongPolyTractFun_iff hpos hp)
      fun _ hpVec ↦ ((strongTractSumCond_one_iff _ _ _).mp hpVec).1)

/-- Optimal scalar exponent for algebraic strong polynomial tractability. -/
theorem algStrongPoly_opt_sInf
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (htract : ∃ p, IsStronglyTractable (s := 1) sol algStrongPolyTractFun p) :
    optParams (stronglyTractableClosure (s := 1) sol algStrongPolyTractFun) =
      {fun _ : Fin 1 ↦ sInf {p : ℝ | 0 ≤ p ∧ ∃ L : ℕ+,
        (∀ d : ℕ+, TailSummable (fun i ↦ min 1 (singVal sol d i ^ p)) L) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ min 1 (singVal sol d i ^ p)) L)}} :=
  stronglyTractable_opt_sInf_eq isTractabilityFun_algStrongPolyTractFun hcomp hpos htract _ fun _ ↦
    and_congr_right fun hp ↦ strongTractSumCond_algStrongPolyTractFun_iff hpos hp

end Example1Sol

end Example1

/-! ### 2. Example 2: Exponential (Strong) Polynomial Tractability & Kritzer–Woźniakowski Bridge -/

section Example2

/-- Exponential polynomial tractability function
`T(x, d, (p, q)) = max 1 (Real.log (1 + x)) ^ p * d ^ q`. -/
noncomputable def expPolyTractFun (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) : ℝ :=
  max 1 (Real.log (1 + x)) ^ p 0 * (d : ℝ) ^ p 1

/-- Definitional formula for `expPolyTractFun`. -/
theorem expPolyTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) :
    expPolyTractFun x d p = max 1 (Real.log (1 + x)) ^ p 0 * (d : ℝ) ^ p 1 := by
  rw [expPolyTractFun]

/-- Small-error infimum limit `TZero expPolyTractFun d p = d ^ p₁` for `0 ≤ p₀`. -/
theorem TZero_expPolyTractFun (d : ℕ+) {p : Fin 2 → ℝ} (hp : 0 ≤ p 0) :
    TZero (s := 2) expPolyTractFun d p = (d : ℝ) ^ p 1 := by
  rw [TZero_two_eq]; exact sInf_image_Ioi_eq_of_ge (fun x _ ↦ by
    rw [expPolyTractFun_def]; exact le_mul_of_one_le_left
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) _).le (Real.one_le_rpow (le_max_left _ _) hp))
    (by rw [expPolyTractFun_def, max_one_log_two_eq, Real.one_rpow, one_mul])

/-- `expPolyTractFun` satisfies `IsTractabilityFun`. -/
theorem isTractabilityFun_expPolyTractFun : IsTractabilityFun (s := 2) expPolyTractFun :=
  isTractabilityFun_rpow_prod (B := fun x ↦ max 1 (Real.log (1 + x)))
    (fun {_ _ _} _ _ ↦ expPolyTractFun_def _ _ _) (fun x _ ↦ le_max_left _ _) max_one_log_two_eq
    (fun _ hx₁ _ _ hle ↦ max_le_max_left 1
      (Real.log_le_log (by linarith [Set.mem_Ioi.mp hx₁]) (by linarith)))
    (tendsto_atTop_mono (fun x ↦ le_max_right 1 _)
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)))
    (fun x hx ↦ by
      have h1 : ContinuousAt (fun t : ℝ ↦ 1 + t) x :=
        (continuous_const.add continuous_id).continuousAt
      have h3 : ContinuousAt (fun t : ℝ ↦ max 1 (Real.log (1 + t))) x :=
        continuousAt_const.max (h1.log (by linarith))
      exact h3.continuousWithinAt)

/-- Exponential strong polynomial tractability function
`T(x, d, p) = max 1 (Real.log (1 + x)) ^ p`. -/
noncomputable def expStrongPolyTractFun (x : ℝ) (_d : ℕ+) (p : Fin 1 → ℝ) : ℝ :=
  max 1 (Real.log (1 + x)) ^ p 0

/-- Definitional formula for `expStrongPolyTractFun`. -/
theorem expStrongPolyTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    expStrongPolyTractFun x d p = max 1 (Real.log (1 + x)) ^ p 0 := by rw [expStrongPolyTractFun]

/-- Small-error infimum limit `TZero expStrongPolyTractFun d p = 1` for `0 ≤ p₀`. -/
theorem TZero_expStrongPolyTractFun (d : ℕ+) {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    TZero (s := 1) expStrongPolyTractFun d p = 1 := by
  rw [TZero_one_eq]; exact sInf_image_Ioi_eq_of_ge (fun x _ ↦ by
    rw [expStrongPolyTractFun_def]; exact Real.one_le_rpow (le_max_left _ _) hp)
    (by rw [expStrongPolyTractFun_def, max_one_log_two_eq, Real.one_rpow])

/-- `expStrongPolyTractFun` satisfies `IsTractabilityFun`. -/
theorem isTractabilityFun_expStrongPolyTractFun :
    IsTractabilityFun (s := 1) expStrongPolyTractFun := by
  refine isTractabilityFun_of_two isTractabilityFun_expPolyTractFun (fun x d p ↦ by
    rw [expStrongPolyTractFun_def, expPolyTractFun_def, vec2_zero, vec2_one, Real.rpow_zero,
      mul_one]) (fun d p hp ↦ ?_)
  simp_rw [expStrongPolyTractFun_def]
  exact (tendsto_rpow_atTop (hp 0)).comp (tendsto_atTop_mono (fun x ↦ le_max_right 1 _)
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)))

section Example2Sol

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

private lemma tractSumCond_expPolyTractFun_iff (sol : ∀ d : ℕ+, F d →L[𝕜] G d)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TractSumCond (s := 2) sol expPolyTractFun (vec2 p q) ↔ ∃ L > (0 : ℝ),
      (∀ d : ℕ+, TailSummable (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
        (Nat.ceil (L * (d : ℝ) ^ q))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-q) * tailSum
        (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
        (Nat.ceil (L * (d : ℝ) ^ q))) :=
  tractSumCond_rpow_prod_iff (fun p d i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
    (fun d p q hp _ ↦ by rw [TZero_expPolyTractFun d (p := vec2 p q) hp, vec2_one])
    (fun p q d i _ _ ↦ by
      rw [expPolyTractFun_def, vec2_zero, vec2_one, mul_inv,
        Real.rpow_neg (Nat.cast_nonneg d), mul_comm]) hp hq

/-- Characterization of exponential polynomial tractability via `ExpPolySumCond`. -/
theorem exists_isTractable_expPolyTractFun_iff_expPolySumCond
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 2) sol expPolyTractFun p) ↔ ExpPolySumCond (singVal sol) := by
  rw [exists_isTractable_iff isTractabilityFun_expPolyTractFun hcomp hpos, expPolySumCond_def]
  refine exists_fin2_iff _ (fun p q hp hq ↦ ?_)
    fun _ hpVec ↦ ((tractSumCond_two_iff _ _ _).mp hpVec).1
  rw [tractSumCond_expPolyTractFun_iff sol hp hq]; simp_rw [tailSummable_def, tailSum_def]

/-- Characterization of the exponential polynomial tractability parameter closure. -/
theorem expPolyTractableClosure_eq
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    tractableClosure (s := 2) sol expPolyTractFun =
      {pStar : Fin 2 → ℝ | 0 ≤ pStar 0 ∧ 0 ≤ pStar 1 ∧
        ∀ p > pStar 0, ∀ q > pStar 1, ∃ L > (0 : ℝ),
          (∀ d : ℕ+, TailSummable (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
            (Nat.ceil (L * (d : ℝ) ^ q))) ∧
          BddAbove (Set.range fun d : ℕ+ ↦
            (d : ℝ) ^ (-q) * tailSum (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
              (Nat.ceil (L * (d : ℝ) ^ q)))} :=
  tractableClosure_fin2_eq isTractabilityFun_expPolyTractFun hcomp hpos _
    fun _ _ hp hq ↦ tractSumCond_expPolyTractFun_iff sol hp hq

/-- Characterization of the Pareto-optimal parameter set for exponential polynomial
tractability. -/
theorem optExpPolyTractableParams_eq
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    optParams (tractableClosure (s := 2) sol expPolyTractFun) =
      optParams (s := 2) {pStar : Fin 2 → ℝ | 0 ≤ pStar 0 ∧ 0 ≤ pStar 1 ∧
        ∀ p > pStar 0, ∀ q > pStar 1, ∃ L > (0 : ℝ),
          (∀ d : ℕ+, TailSummable (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
            (Nat.ceil (L * (d : ℝ) ^ q))) ∧
          BddAbove (Set.range fun d : ℕ+ ↦
            (d : ℝ) ^ (-q) * tailSum (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
              (Nat.ceil (L * (d : ℝ) ^ q)))} :=
  congrArg (optParams (s := 2)) (expPolyTractableClosure_eq hcomp hpos)

private lemma strongTractSumCond_expStrongPolyTractFun_iff (sol : ∀ d : ℕ+, F d →L[𝕜] G d)
    {p : ℝ} (hp : 0 ≤ p) :
    StrongTractSumCond (s := 1) sol expStrongPolyTractFun (fun _ : Fin 1 ↦ p) ↔ ∃ L : ℕ+,
      (∀ d : ℕ+, TailSummable (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹) L) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        tailSum (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹) L) :=
  strongTractSumCond_rpow_iff (fun p d i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹)
    (fun _ _ _ _ ↦ by rw [expStrongPolyTractFun_def]) hp

/-- Characterization of exponential strong polynomial tractability via `ExpStrongPolySumCond`. -/
theorem exists_isStronglyTractable_expStrongPolyTractFun_iff_expStrongPolySumCond
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsStronglyTractable (s := 1) sol expStrongPolyTractFun p) ↔
      ExpStrongPolySumCond (singVal sol) := by
  rw [exists_isStronglyTractable_iff isTractabilityFun_expStrongPolyTractFun hcomp hpos,
    expStrongPolySumCond_def]
  refine exists_fin1_iff _ (fun p hp ↦ ?_)
    fun _ hpVec ↦ ((strongTractSumCond_one_iff _ _ _).mp hpVec).1
  rw [strongTractSumCond_expStrongPolyTractFun_iff sol hp]
  simp_rw [tailSummable_def, tailSum_def, PNat.coe_le_coe]

/-- Optimal scalar exponent for exponential strong polynomial tractability. -/
theorem expStrongPoly_opt_sInf
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (htract : ∃ p, IsStronglyTractable (s := 1) sol expStrongPolyTractFun p) :
    optParams (stronglyTractableClosure (s := 1) sol expStrongPolyTractFun) =
      {fun _ : Fin 1 ↦ sInf {p : ℝ | 0 ≤ p ∧ ∃ L : ℕ+,
        (∀ d : ℕ+, TailSummable (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹) L) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          tailSum (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ p)⁻¹) L)}} :=
  stronglyTractable_opt_sInf_eq isTractabilityFun_expStrongPolyTractFun hcomp hpos htract _ fun _ ↦
    and_congr_right fun hp ↦ strongTractSumCond_expStrongPolyTractFun_iff sol hp

/-- Kritzer–Woźniakowski equivalence for exponential polynomial tractability. -/
theorem exists_isTractable_expPolyTractFun_iff_kw
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 2) sol expPolyTractFun p) ↔ KWExpPolySumCond (singVal sol) :=
  (exists_isTractable_expPolyTractFun_iff_expPolySumCond hcomp hpos).trans
    (expPolySumCond_iff_kwExpPolySumCond
      (fun d i ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d) i) (fun d ↦ singVal_antitone sol d))

/-- Kritzer–Woźniakowski equivalence for exponential strong polynomial tractability. -/
theorem exists_isStronglyTractable_expStrongPolyTractFun_iff_kw
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsStronglyTractable (s := 1) sol expStrongPolyTractFun p) ↔
      KWExpStrongPolySumCond (singVal sol) :=
  (exists_isStronglyTractable_expStrongPolyTractFun_iff_expStrongPolySumCond hcomp hpos).trans
    (expStrongPolySumCond_iff_kwExpStrongPolySumCond
      (fun d i ↦ (singVal_pos_iff_infinite sol d).mpr (hpos d) i) (fun d ↦ singVal_antitone sol d))

end Example2Sol

end Example2

/-! ### 3. Example 3: (Strong) Separable Tractability -/

section Example3

/-- Separable tractability function `T(x, d, (p, q)) = φ x p * ψ d q`. -/
def sepTractFun (φ : ℝ → ℝ → ℝ) (ψ : ℕ+ → ℝ → ℝ) (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) : ℝ :=
  φ x (p 0) * ψ d (p 1)

/-- Definitional formula for `sepTractFun`. -/
theorem sepTractFun_def (φ : ℝ → ℝ → ℝ) (ψ : ℕ+ → ℝ → ℝ) (x : ℝ) (d : ℕ+) (p : Fin 2 → ℝ) :
    sepTractFun φ ψ x d p = φ x (p 0) * ψ d (p 1) := by rw [sepTractFun]

/-- Small-error infimum limit of `sepTractFun`. -/
theorem TZero_sepTractFun {φ : ℝ → ℝ → ℝ} {ψ : ℕ+ → ℝ → ℝ}
    (hφ_pos : ∀ {x p : ℝ}, 0 < x → 0 ≤ p → 0 < φ x p)
    (hψ_pos : ∀ {d : ℕ+} {q : ℝ}, 0 ≤ q → 0 < ψ d q)
    (d : ℕ+) {p : Fin 2 → ℝ} (hp : 0 ≤ p 0) (hq : 0 ≤ p 1) :
    TZero (s := 2) (sepTractFun φ ψ) d p = sInf ((fun x ↦ φ x (p 0)) '' Set.Ioi 0) * ψ d (p 1) := by
  rw [TZero_two_eq]; simp_rw [sepTractFun_def]
  exact sInf_image_mul_const ⟨1, zero_lt_one⟩
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hφ_pos hx hp).le⟩ (hψ_pos hq).le

/-- Strong separable tractability function `T(x, d, p) = φ x p`. -/
def sepStrongTractFun (φ : ℝ → ℝ → ℝ) (x : ℝ) (_d : ℕ+) (p : Fin 1 → ℝ) : ℝ := φ x (p 0)

/-- Definitional formula for `sepStrongTractFun`. -/
theorem sepStrongTractFun_def (φ : ℝ → ℝ → ℝ) (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    sepStrongTractFun φ x d p = φ x (p 0) := by rw [sepStrongTractFun]

/-- Small-error infimum limit of `sepStrongTractFun`. -/
theorem TZero_sepStrongTractFun (φ : ℝ → ℝ → ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    TZero (s := 1) (sepStrongTractFun φ) d p = sInf ((fun x ↦ φ x (p 0)) '' Set.Ioi 0) := by
  rw [TZero_one_eq]; simp_rw [sepStrongTractFun_def]

private lemma φZero_pos_of_ge {φ : ℝ → ℝ → ℝ}
    (hφ_pos : ∀ {x p : ℝ}, 0 < x → 0 ≤ p → 0 < φ x p)
    (hφ_mono : ∀ {x₁ x₂ p₁ p₂ : ℝ}, 0 < x₁ → x₁ ≤ x₂ → 0 ≤ p₁ → p₁ ≤ p₂ → φ x₁ p₁ ≤ φ x₂ p₂)
    (hφ0_pos : 0 < sInf ((fun x ↦ φ x 0) '' Set.Ioi 0)) {p : ℝ} (hp : 0 ≤ p) :
    0 < sInf ((fun x ↦ φ x p) '' Set.Ioi 0) := by
  have hbdd : BddBelow ((fun x ↦ φ x 0) '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hφ_pos hy le_rfl).le⟩
  have hne : ((fun x ↦ φ x p) '' Set.Ioi 0).Nonempty := ⟨φ 1 p, 1, zero_lt_one, rfl⟩
  have hle : sInf ((fun x ↦ φ x 0) '' Set.Ioi 0) ≤ sInf ((fun x ↦ φ x p) '' Set.Ioi 0) :=
    le_csInf hne (by
      rintro _ ⟨x, hx, rfl⟩; exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans (hφ_mono hx le_rfl le_rfl hp))
  exact hφ0_pos.trans_le hle

section SepSolHelpers

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

private lemma tractSumCond_sepTractFun_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {φ : ℝ → ℝ → ℝ} {ψ : ℕ+ → ℝ → ℝ}
    (hφ_pos : ∀ {x p : ℝ}, 0 < x → 0 ≤ p → 0 < φ x p)
    (hψ_pos : ∀ {d : ℕ+} {q : ℝ}, 0 ≤ q → 0 < ψ d q)
    (hφ_mono : ∀ {x₁ x₂ p₁ p₂ : ℝ}, 0 < x₁ → x₁ ≤ x₂ → 0 ≤ p₁ → p₁ ≤ p₂ → φ x₁ p₁ ≤ φ x₂ p₂)
    (hφ0_pos : 0 < sInf ((fun x ↦ φ x 0) '' Set.Ioi 0)) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    TractSumCond (s := 2) sol (sepTractFun φ ψ) (vec2 p q) ↔ ∃ L > (0 : ℝ),
      (∀ d : ℕ+, TailSummable (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) (Nat.ceil (L * ψ d q))) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        (ψ d q)⁻¹ * tailSum (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) (Nat.ceil (L * ψ d q))) := by
  rw [tractSumCond_two_iff]
  have hc_pos := φZero_pos_of_ge hφ_pos hφ_mono hφ0_pos hp
  have htz : ∀ d : ℕ+, TZero (s := 2) (sepTractFun φ ψ) d (vec2 p q) =
      sInf ((fun x ↦ φ x p) '' Set.Ioi 0) * ψ d q :=
    fun d ↦ by rw [TZero_sepTractFun hφ_pos hψ_pos d hp hq, vec2_zero, vec2_one]
  have hterm : ∀ d : ℕ+, (fun i : ℕ+ ↦ (sepTractFun φ ψ (singVal sol d i)⁻¹ d (vec2 p q))⁻¹) =
      fun i : ℕ+ ↦ (ψ d q)⁻¹ * (φ (singVal sol d i)⁻¹ p)⁻¹ :=
    fun d ↦ funext fun i ↦ by rw [sepTractFun_def, vec2_zero, vec2_one, mul_inv, mul_comm]
  simp only [(paramNonneg_fin2_iff (vec2 p q)).mpr ⟨hp, hq⟩, true_and, htz, hterm]
  refine (exists_congr fun L ↦ and_congr_right fun _ ↦ ?_).trans
    (exists_pos_ceil_mul_const hc_pos (fun d ↦ ψ d q) fun N ↦
      (∀ d : ℕ+, TailSummable (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) (N d)) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        (ψ d q)⁻¹ * tailSum (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) (N d)))
  refine and_congr (forall_congr' fun d ↦ tailSummable_const_mul (inv_ne_zero (hψ_pos hq).ne')) ?_
  simp_rw [tailSum_const_mul]

private lemma strongTractSumCond_sepStrongTractFun_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {φ : ℝ → ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p) :
    StrongTractSumCond (s := 1) sol (sepStrongTractFun φ) (fun _ : Fin 1 ↦ p) ↔ ∃ L : ℕ+,
      (∀ d : ℕ+, TailSummable (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) L) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) L) :=
  strongTractSumCond_rpow_iff (fun p d i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹)
    (fun _ _ _ _ ↦ by rw [sepStrongTractFun_def]) hp

private lemma sepStrongTract_not_zero {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {φ : ℝ → ℝ → ℝ}
    (hφ_pos : ∀ {x p : ℝ}, 0 < x → 0 ≤ p → 0 < φ x p)
    (hφ_pow : ∀ (p τ : ℝ), 0 ≤ p → 1 ≤ τ → ∃ K > 0, ∀ x : ℝ, 0 < x → φ x p ^ τ ≤ K * φ x (τ * p))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    ¬ StrongTractSumCond (s := 1) sol (sepStrongTractFun φ) (fun _ : Fin 1 ↦ 0) := by
  intro hcond
  obtain ⟨L, hsum, _⟩ := (strongTractSumCond_sepStrongTractFun_iff (le_refl 0)).mp hcond
  obtain ⟨K, hK, hpow⟩ := hφ_pow 0 2 le_rfl one_le_two
  have hbdd : ∀ x : ℝ, 0 < x → φ x 0 ≤ K := fun x hx ↦
    le_of_mul_le_mul_right (by simpa [mul_zero, Real.rpow_two, sq] using hpow x hx)
      (hφ_pos hx le_rfl)
  let shift : ℕ → ℕ+ := fun k ↦ ⟨(L : ℕ) + k, Nat.add_pos_left L.pos k⟩
  have hshift_inj : Function.Injective shift := fun k₁ k₂ h ↦ by
    have hv := congrArg PNat.val h; change (L : ℕ) + k₁ = (L : ℕ) + k₂ at hv; omega
  have htend : Tendsto (fun k : ℕ ↦ (φ (singVal sol 1 (shift k))⁻¹ 0)⁻¹) atTop (𝓝 0) := by
    refine (((tailSummable_def _ _).mp (hsum 1)).comp_injective hshift_inj).tendsto_atTop_zero.congr
      fun k ↦ ?_
    have hk : (L : ℕ) ≤ (shift k : ℕ) := by change (L : ℕ) ≤ (L : ℕ) + k; omega
    simp only [Function.comp_apply, hk, ↓reduceIte]
  obtain ⟨k, _⟩ := (htend.eventually (eventually_lt_nhds (inv_pos.mpr hK))).exists
  have hlam : 0 < singVal sol 1 (shift k) := (singVal_pos_iff_infinite sol 1).mpr (hpos 1) _
  linarith [inv_anti₀ (hφ_pos (inv_pos.mpr hlam) le_rfl) (hbdd _ (inv_pos.mpr hlam))]

end SepSolHelpers

section SepAssumptions

variable {φ : ℝ → ℝ → ℝ}
  (hφ_pos : ∀ {x p : ℝ}, 0 < x → 0 ≤ p → 0 < φ x p)
  (hφ_mono : ∀ {x₁ x₂ p₁ p₂ : ℝ}, 0 < x₁ → x₁ ≤ x₂ → 0 ≤ p₁ → p₁ ≤ p₂ → φ x₁ p₁ ≤ φ x₂ p₂)
  (hφ0_pos : 0 < sInf ((fun x ↦ φ x 0) '' Set.Ioi 0))
  (hφ_lim : ∀ {p : ℝ}, 0 < p → Tendsto (fun x ↦ φ x p) atTop atTop)
  (hφ_rc : ∀ (p x : ℝ), 0 ≤ p → 0 < x → ContinuousWithinAt (fun t ↦ φ t p) (Set.Ici x) x)
  (hφ_pow : ∀ (p τ : ℝ), 0 ≤ p → 1 ≤ τ → ∃ K > 0, ∀ x : ℝ, 0 < x → φ x p ^ τ ≤ K * φ x (τ * p))

section SepGeneral

variable {ψ : ℕ+ → ℝ → ℝ}
  (hψ_pos : ∀ {d : ℕ+} {q : ℝ}, 0 ≤ q → 0 < ψ d q)
  (hψ_mono : ∀ {d₁ d₂ : ℕ+} {q₁ q₂ : ℝ}, d₁ ≤ d₂ → 0 ≤ q₁ → q₁ ≤ q₂ → ψ d₁ q₁ ≤ ψ d₂ q₂)
  (hψ_pow : ∀ (q τ : ℝ), 0 ≤ q → 1 ≤ τ → ∃ K > 0, ∀ d : ℕ+, ψ d q ^ τ ≤ K * ψ d (τ * q))

include hφ_pos hψ_pos hφ_mono hψ_mono hφ0_pos hφ_lim hφ_rc hφ_pow hψ_pow in
/-- Under positivity, monotonicity, positive `φ(·, 0)` infimum, divergence at positive parameters,
right-continuity in `x > 0`, and power-scaling on `0 ≤ p, q` and `1 ≤ τ`, `sepTractFun φ ψ` is a
`IsTractabilityFun`. -/
theorem isTractabilityFun_sepTractFun : IsTractabilityFun (s := 2) (sepTractFun φ ψ) := by
  refine mk_isTractabilityFun₂
    (fun {x d p} hx hp ↦ by rw [sepTractFun_def]; exact mul_pos (hφ_pos hx (hp 0)) (hψ_pos (hp 1)))
    (fun {x₁ x₂ d₁ d₂ p₁ p₂} hx₁ hx hd hp₁ hp ↦ by
      rw [sepTractFun_def, sepTractFun_def]
      exact mul_le_mul (hφ_mono hx₁ hx (hp₁ 0) (hp 0)) (hψ_mono hd (hp₁ 1) (hp 1))
        (hψ_pos (hp₁ 1)).le (hφ_pos (hx₁.trans_le hx) ((hp₁ 0).trans (hp 0))).le)
    (by rw [TZero_sepTractFun hφ_pos hψ_pos 1 (le_refl (0 : ℝ)) (le_refl (0 : ℝ))]
        exact mul_pos hφ0_pos (hψ_pos le_rfl))
    (fun d p hp ↦ by
      simp_rw [sepTractFun_def]; exact (hφ_lim (hp 0)).atTop_mul_const (hψ_pos (hp 1).le))
    (fun d p x hp hx ↦ by
      simp_rw [sepTractFun_def]; exact (hφ_rc (p 0) x (hp 0) hx).mul_const (ψ d (p 1)))
    (fun p τ hp hτ ↦ ?_)
  obtain ⟨K₁, hK₁, h₁⟩ := hφ_pow (p 0) τ (hp 0) hτ; obtain ⟨K₂, hK₂, h₂⟩ := hψ_pow (p 1) τ (hp 1) hτ
  refine ⟨K₁ * K₂, mul_pos hK₁ hK₂, fun x d hx ↦ ?_⟩
  rw [sepTractFun_def, sepTractFun_def, Real.mul_rpow (hφ_pos hx (hp 0)).le (hψ_pos (hp 1)).le]
  have hmul := mul_le_mul (h₁ x hx) (h₂ d) (Real.rpow_nonneg (hψ_pos (hp 1)).le τ)
    (mul_pos hK₁ (hφ_pos hx (mul_nonneg (by positivity) (hp 0)))).le
  refine hmul.trans_eq ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring

end SepGeneral

include hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow in
/-- Under positivity, monotonicity, positive `φ(·, 0)` infimum, divergence at positive parameters,
right-continuity in `x > 0`, and power-scaling on `0 ≤ p` and `1 ≤ τ`, `sepStrongTractFun φ` is a
`IsTractabilityFun`. -/
theorem isTractabilityFun_sepStrongTractFun :
    IsTractabilityFun (s := 1) (sepStrongTractFun φ) := by
  have hT₂ : IsTractabilityFun (s := 2) (sepTractFun φ (fun _ _ ↦ 1)) :=
    isTractabilityFun_sepTractFun hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow
      (fun _ ↦ zero_lt_one) (fun _ _ _ ↦ le_rfl) fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  exact isTractabilityFun_of_two hT₂
    (fun x d p ↦ by rw [sepStrongTractFun_def, sepTractFun_def, vec2_zero, mul_one])
    (fun d p hp ↦ by simp_rw [sepStrongTractFun_def]; exact hφ_lim (hp 0))

section Example3Sol

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

include hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow in
/-- Characterization of separable tractability. -/
theorem exists_isTractable_sepTractFun_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {ψ : ℕ+ → ℝ → ℝ}
    (hψ_pos : ∀ {d : ℕ+} {q : ℝ}, 0 ≤ q → 0 < ψ d q)
    (hψ_mono : ∀ {d₁ d₂ : ℕ+} {q₁ q₂ : ℝ}, d₁ ≤ d₂ → 0 ≤ q₁ → q₁ ≤ q₂ → ψ d₁ q₁ ≤ ψ d₂ q₂)
    (hψ_pow : ∀ (q τ : ℝ), 0 ≤ q → 1 ≤ τ → ∃ K > 0, ∀ d : ℕ+, ψ d q ^ τ ≤ K * ψ d (τ * q))
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 2) sol (sepTractFun φ ψ) p) ↔
      ∃ p > (0 : ℝ), ∃ q > (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, TailSummable (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) (Nat.ceil (L * ψ d q))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          (ψ d q)⁻¹ * tailSum (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) (Nat.ceil (L * ψ d q))) := by
  have hT := isTractabilityFun_sepTractFun hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow
    hψ_pos hψ_mono hψ_pow
  constructor
  · rintro ⟨pVec, hpVec⟩; let p₀ : ℝ := pVec 0; let q₀ : ℝ := pVec 1
    have hpVec' : IsTractable (s := 2) sol (sepTractFun φ ψ) (vec2 p₀ q₀) := by
      have h : vec2 p₀ q₀ = pVec := vec2_eta pVec; rwa [h]
    have h01 := (paramNonneg_fin2_iff (vec2 p₀ q₀)).mp ((isTractable_def _ _ _).mp hpVec').1
    have hp₀ : 0 ≤ p₀ := h01.1; have hq₀ : 0 ≤ q₀ := h01.2
    have hcond := tractSumCond_smul_of_isTractable hT hcomp hpos one_lt_two
      (hpVec'.mono hT.toIsBaseTractabilityFun (p₂ := vec2 (p₀ + 1) (q₀ + 1))
        ((paramLe_fin2_iff _ _).mpr ⟨by simp [vec2_zero], by simp [vec2_one]⟩))
    have hsmul : (2 : ℝ) • vec2 (p₀ + 1) (q₀ + 1) = vec2 (2 * (p₀ + 1)) (2 * (q₀ + 1)) := by
      ext j; fin_cases j <;> simp [vec2_zero, vec2_one]
    have hcond' : TractSumCond (s := 2) sol (sepTractFun φ ψ)
        (vec2 (2 * (p₀ + 1)) (2 * (q₀ + 1))) := hsmul ▸ hcond
    exact ⟨2 * (p₀ + 1), by linarith, 2 * (q₀ + 1), by linarith,
      (tractSumCond_sepTractFun_iff hφ_pos hψ_pos hφ_mono hφ0_pos (by linarith) (by linarith)).mp
        hcond'⟩
  · rintro ⟨p, hp, q, hq, hcond⟩
    exact ⟨vec2 p q, isTractable_of_tractSumCond hT.toIsBaseTractabilityFun hcomp hpos
      ((tractSumCond_sepTractFun_iff hφ_pos hψ_pos hφ_mono hφ0_pos hp.le hq.le).mpr hcond)⟩

include hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow in
/-- Characterization of strong separable tractability. -/
theorem exists_isStronglyTractable_sepStrongTractFun_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsStronglyTractable (s := 1) sol (sepStrongTractFun φ) p) ↔
      ∃ p > (0 : ℝ), ∃ L : ℕ+,
        (∀ d : ℕ+, TailSummable (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) L) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) L) := by
  have hT := isTractabilityFun_sepStrongTractFun hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow
  constructor
  · rintro ⟨pVec, hpVec⟩; let p₀ : ℝ := pVec 0
    have hpVec' : IsStronglyTractable (s := 1) sol (sepStrongTractFun φ) (fun _ : Fin 1 ↦ p₀) := by
      have h : (fun _ : Fin 1 ↦ p₀) = pVec := fin1_eta pVec; rwa [h]
    have hp_nn : 0 ≤ p₀ := (paramNonneg_fin1_iff (fun _ : Fin 1 ↦ p₀)).mp
      ((isStronglyTractable_def _ _ _).mp hpVec').1
    have hcond := strongTractSumCond_smul_of_isStronglyTractable hT hcomp hpos one_lt_two
      (hpVec'.mono hT.toIsBaseTractabilityFun (p₂ := fun _ : Fin 1 ↦ p₀ + 1)
        ((paramLe_fin1_iff _ _).mpr (by linarith)))
    have hsmul : (2 : ℝ) • (fun _ : Fin 1 ↦ p₀ + 1) = fun _ : Fin 1 ↦ 2 * (p₀ + 1) := by
      ext j; simp [Pi.smul_apply, smul_eq_mul]
    have hcond' : StrongTractSumCond (s := 1) sol (sepStrongTractFun φ)
        (fun _ : Fin 1 ↦ 2 * (p₀ + 1)) := hsmul ▸ hcond
    exact ⟨2 * (p₀ + 1), by linarith, (strongTractSumCond_sepStrongTractFun_iff (by linarith)).mp
      hcond'⟩
  · rintro ⟨p, hp, hcond⟩
    exact ⟨fun _ ↦ p, isStronglyTractable_of_strongTractSumCond hT.toIsBaseTractabilityFun
      hcomp hpos ((strongTractSumCond_sepStrongTractFun_iff hp.le).mpr hcond)⟩

include hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow in
/-- Optimal scalar exponent for strong separable tractability. -/
theorem sepStrongTract_opt_sInf {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (htract : ∃ p, IsStronglyTractable (s := 1) sol (sepStrongTractFun φ) p) :
    optParams (stronglyTractableClosure (s := 1) sol (sepStrongTractFun φ)) =
      {fun _ : Fin 1 ↦ sInf {p : ℝ | 0 < p ∧ ∃ L : ℕ+,
        (∀ d : ℕ+, TailSummable (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) L) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ tailSum (fun i ↦ (φ (singVal sol d i)⁻¹ p)⁻¹) L)}} := by
  refine stronglyTractable_opt_sInf_eq
    (isTractabilityFun_sepStrongTractFun hφ_pos hφ_mono hφ0_pos hφ_lim hφ_rc hφ_pow)
    hcomp hpos htract _ fun p ↦ ⟨fun ⟨hp0, hcond⟩ ↦ ?_, fun ⟨hp_pos, hcond⟩ ↦
      ⟨hp_pos.le, (strongTractSumCond_sepStrongTractFun_iff hp_pos.le).mpr hcond⟩⟩
  rcases hp0.eq_or_lt with rfl | hp_pos
  · exact absurd hcond (sepStrongTract_not_zero hφ_pos hφ_pow hpos)
  · exact ⟨hp_pos, (strongTractSumCond_sepStrongTractFun_iff hp0).mp hcond⟩

end Example3Sol

end SepAssumptions

end Example3

/-! ### 4. Example 4: Non-Separable Tractability -/

section Example4

/-- Non-separable tractability function `T(x, d, p) = Real.exp (p * φHat x * ψHat d)`. -/
noncomputable def nonSepTractFun (φHat : ℝ → ℝ) (ψHat : ℕ+ → ℝ)
    (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) : ℝ := Real.exp (p 0 * φHat x * ψHat d)

/-- Definitional formula for `nonSepTractFun`. -/
theorem nonSepTractFun_def (φHat : ℝ → ℝ) (ψHat : ℕ+ → ℝ) (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    nonSepTractFun φHat ψHat x d p = Real.exp (p 0 * φHat x * ψHat d) := by rw [nonSepTractFun]

/-- Small-error infimum limit `TZero (nonSepTractFun φHat ψHat) d p = exp(p₀ * φ̂₀ * ψ̂(d))`
for `0 ≤ p₀`, where `φ̂₀ = sInf (φHat '' Set.Ioi 0)`. -/
theorem TZero_nonSepTractFun {φHat : ℝ → ℝ} {ψHat : ℕ+ → ℝ}
    (hφ_pos : ∀ {x : ℝ}, 0 < x → 0 < φHat x) (hψ_pos : ∀ d : ℕ+, 0 < ψHat d)
    (d : ℕ+) {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    TZero (s := 1) (nonSepTractFun φHat ψHat) d p =
      Real.exp (p 0 * sInf (φHat '' Set.Ioi 0) * ψHat d) := by
  rw [TZero_one_eq]; simp_rw [nonSepTractFun_def]; set φ₀ : ℝ := sInf (φHat '' Set.Ioi 0)
  have hne : (φHat '' Set.Ioi 0).Nonempty := ⟨φHat 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow (φHat '' Set.Ioi 0) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hφ_pos hx).le⟩
  refine le_antisymm ?_ (le_csInf ⟨_, 1, zero_lt_one, rfl⟩ (by
    rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨x, hx, rfl⟩) hp) (hψ_pos d).le)))
  rcases hp.eq_or_lt with hp0 | hp_pos
  · rw [← hp0]; exact csInf_le ⟨Real.exp (0 * φ₀ * ψHat d), by rintro _ ⟨x, _, rfl⟩; simp⟩
      ⟨1, zero_lt_one, by simp⟩
  · by_contra hgt; push Not at hgt
    set b : ℝ := sInf ((fun x ↦ Real.exp (p 0 * φHat x * ψHat d)) '' Set.Ioi 0)
    have hb_pos : 0 < b := (Real.exp_pos _).trans hgt
    have hbdd_exp : BddBelow ((fun x ↦ Real.exp (p 0 * φHat x * ψHat d)) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact (Real.exp_pos _).le⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := (csInf_lt_iff hbdd ⟨φHat 1, 1, zero_lt_one, rfl⟩).mp
      ((lt_div_iff₀ (mul_pos hp_pos (hψ_pos d))).mpr
        (by have := (Real.lt_log_iff_exp_lt hb_pos).mpr hgt; linarith))
    have hexp_lt : Real.exp (p 0 * φHat x * ψHat d) < b := (Real.lt_log_iff_exp_lt hb_pos).mp
      (by have := (lt_div_iff₀ (mul_pos hp_pos (hψ_pos d))).mp hx_lt; linarith)
    exact ((csInf_le hbdd_exp ⟨x, hx, rfl⟩).trans_lt hexp_lt).false

section NonSepAssumptions

variable {φHat : ℝ → ℝ} {ψHat : ℕ+ → ℝ}
  (hφ_pos : ∀ {x : ℝ}, 0 < x → 0 < φHat x) (hφ_mono : MonotoneOn φHat (Set.Ioi 0))
  (hφ_lim : Tendsto φHat atTop atTop)
  (hφ_rc : ∀ x : ℝ, 0 < x → ContinuousWithinAt φHat (Set.Ici x) x)
  (hψ_pos : ∀ d : ℕ+, 0 < ψHat d) (hψ_mono : Monotone ψHat)

include hφ_pos hφ_mono hφ_lim hφ_rc hψ_pos hψ_mono in
/-- Under positivity, monotonicity, divergence at infinity, and right-continuity on `(0, ∞)` of
`φHat`, together with positivity and monotonicity of `ψHat`, `nonSepTractFun φHat ψHat` satisfies
`IsTractabilityFun`. -/
theorem isTractabilityFun_nonSepTractFun :
    IsTractabilityFun (s := 1) (nonSepTractFun φHat ψHat) := by
  refine mk_isTractabilityFun₁ (fun {_ _ _} _ _ ↦ by rw [nonSepTractFun_def]; exact Real.exp_pos _)
    (fun {x₁ x₂ d₁ d₂ p₁ p₂} hx₁ hx hd hp₁ hp ↦ ?_)
    (by rw [TZero_nonSepTractFun hφ_pos hψ_pos 1 (le_refl (0 : ℝ))]; exact Real.exp_pos _)
    (fun d p hp ↦ by
      simp_rw [nonSepTractFun_def]; exact Real.tendsto_exp_atTop.comp
        ((hφ_lim.const_mul_atTop (hp 0)).atTop_mul_const (hψ_pos d)))
    (fun d p x _ hx ↦ by
      simp_rw [nonSepTractFun_def]; exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (((hφ_rc x hx).const_mul (p 0)).mul_const (ψHat d)))
    (fun p τ _ _ ↦ ⟨1, zero_lt_one, fun x d _ ↦ by
      rw [one_mul, nonSepTractFun_def, nonSepTractFun_def, ← Real.exp_mul]
      refine le_of_eq ?_; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩)
  rw [nonSepTractFun_def, nonSepTractFun_def, Real.exp_le_exp]
  have hx₂ : 0 < x₂ := hx₁.trans_le hx
  exact mul_le_mul (mul_le_mul (hp 0) (hφ_mono hx₁ hx₂ hx) (hφ_pos hx₁).le ((hp₁ 0).trans (hp 0)))
    (hψ_mono hd) (hψ_pos d₁).le (mul_nonneg ((hp₁ 0).trans (hp 0)) (hφ_pos hx₂).le)

section Example4Sol

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

include hφ_pos hφ_mono hφ_lim hφ_rc hψ_pos hψ_mono in
/-- Characterization of non-separable tractability (repaired with `\exp` in the lower index and
explicit summability). -/
theorem exists_isTractable_nonSepTractFun_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 1) sol (nonSepTractFun φHat ψHat) p) ↔
      ∃ p ≥ (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, TailSummable (fun i ↦ Real.exp (-(p * φHat (singVal sol d i)⁻¹ * ψHat d)))
          (Nat.ceil (L * Real.exp (p * sInf (φHat '' Set.Ioi 0) * ψHat d)))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          tailSum (fun i ↦ Real.exp (-(p * φHat (singVal sol d i)⁻¹ * ψHat d)))
            (Nat.ceil (L * Real.exp (p * sInf (φHat '' Set.Ioi 0) * ψHat d)))) := by
  have hT := isTractabilityFun_nonSepTractFun hφ_pos hφ_mono hφ_lim hφ_rc hψ_pos hψ_mono
  rw [exists_isTractable_iff hT hcomp hpos]
  refine exists_fin1_iff _ (fun p hp ↦ ?_) (fun _ hpV ↦ ((tractSumCond_one_iff _ _ _).mp hpV).1)
  rw [tractSumCond_one_iff]
  have hterm : ∀ d : ℕ+,
      (fun i : ℕ+ ↦ (nonSepTractFun φHat ψHat (singVal sol d i)⁻¹ d (fun _ : Fin 1 ↦ p))⁻¹) =
        fun i : ℕ+ ↦ Real.exp (-(p * φHat (singVal sol d i)⁻¹ * ψHat d)) :=
    fun d ↦ funext fun i ↦ by rw [nonSepTractFun_def, ← Real.exp_neg]
  simp only [(paramNonneg_fin1_iff (fun _ : Fin 1 ↦ p)).mpr hp, true_and,
    fun d ↦ TZero_nonSepTractFun hφ_pos hψ_pos d (p := fun _ : Fin 1 ↦ p) hp, hterm]

end Example4Sol

end NonSepAssumptions

end Example4

/-! ### 5. Example 5: Algebraic Quasi-Polynomial Tractability -/

section Example5

/-- Algebraic quasi-polynomial tractability function
`T(x, d, p) = Real.exp (p * (1 + Real.log (max 1 x)) * (1 + Real.log d))`. -/
noncomputable def algQuasiPolyTractFun (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) : ℝ :=
  Real.exp (p 0 * (1 + Real.log (max 1 x)) * (1 + Real.log (d : ℝ)))

/-- Definitional formula for `algQuasiPolyTractFun`. -/
theorem algQuasiPolyTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    algQuasiPolyTractFun x d p =
      Real.exp (p 0 * (1 + Real.log (max 1 x)) * (1 + Real.log (d : ℝ))) := by
  rw [algQuasiPolyTractFun]

/-- Product-form expansion of `algQuasiPolyTractFun`. -/
theorem algQuasiPolyTractFun_eq (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    algQuasiPolyTractFun x d p =
      Real.exp (p 0) * max 1 x ^ (p 0 * (1 + Real.log (d : ℝ))) * (d : ℝ) ^ (p 0) := by
  rw [algQuasiPolyTractFun_def]
  exact exp_quasi_mul_eq (zero_lt_one.trans_le (le_max_left 1 x)) (Nat.cast_pos.mpr d.pos) (p 0)

private lemma quasi_psi_props :
    (∀ d : ℕ+, 0 < 1 + Real.log (d : ℝ)) ∧ Monotone (fun d : ℕ+ ↦ 1 + Real.log (d : ℝ)) :=
  ⟨fun d ↦ by linarith [Real.log_nonneg (by exact_mod_cast d.pos : (1 : ℝ) ≤ (d : ℝ))],
   fun d₁ d₂ hd ↦ add_le_add_right
     (Real.log_le_log (Nat.cast_pos.mpr d₁.pos) (by exact_mod_cast hd)) 1⟩

private lemma TZero_quasi_eq {T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ} (B : ℝ → ℝ)
    (hTeq : ∀ x d p, T x d p = Real.exp (p 0 * (1 + Real.log (B x)) * (1 + Real.log (d : ℝ))))
    (hB1 : ∀ x : ℝ, 0 < x → 1 ≤ B x) (hB_at1 : B 1 = 1) (d : ℕ+) {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    TZero (s := 1) T d p = Real.exp (p 0 * (1 + Real.log (d : ℝ))) := by
  rw [TZero_one_eq]; refine sInf_image_Ioi_eq_of_ge (fun x hx ↦ ?_)
    (by rw [hTeq, hB_at1, Real.log_one, add_zero, mul_one])
  rw [hTeq, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hp (by linarith [Real.log_nonneg (hB1 x hx)])) (quasi_psi_props.1 d).le

private lemma isTractabilityFun_quasi_eq {T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ} (B : ℝ → ℝ)
    (hTeq : ∀ x d p, T x d p = Real.exp (p 0 * (1 + Real.log (B x)) * (1 + Real.log (d : ℝ))))
    (hB1 : ∀ x : ℝ, 0 < x → 1 ≤ B x) (hB_mono : MonotoneOn B (Set.Ioi 0))
    (hB_lim : Tendsto B atTop atTop) (hB_rc : ∀ x : ℝ, 0 < x → ContinuousAt B x) :
    IsTractabilityFun (s := 1) T := by
  have heq : T = nonSepTractFun (fun x ↦ 1 + Real.log (B x)) (fun d ↦ 1 + Real.log (d : ℝ)) := by
    ext x d p; rw [hTeq, nonSepTractFun_def]
  rw [heq]; exact isTractabilityFun_nonSepTractFun
    (fun {x} hx ↦ by linarith [Real.log_nonneg (hB1 x hx)])
    (fun x₁ hx₁ x₂ _ hle ↦ add_le_add_right (Real.log_le_log (zero_lt_one.trans_le (hB1 x₁ hx₁))
      (hB_mono hx₁ (hx₁.trans_le hle) hle)) 1)
    (tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp hB_lim))
    (fun x hx ↦ (continuousAt_const.add
      ((hB_rc x hx).log (zero_lt_one.trans_le (hB1 x hx)).ne')).continuousWithinAt)
    quasi_psi_props.1 quasi_psi_props.2

/-- Small-error infimum limit `TZero algQuasiPolyTractFun d p = exp(p₀ * (1 + log d))` for
`0 ≤ p₀`. -/
theorem TZero_algQuasiPolyTractFun (d : ℕ+) {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    TZero (s := 1) algQuasiPolyTractFun d p = Real.exp (p 0 * (1 + Real.log (d : ℝ))) :=
  TZero_quasi_eq (fun x ↦ max 1 x) algQuasiPolyTractFun_def (fun x _ ↦ le_max_left 1 x)
    (max_self 1) d hp

/-- `algQuasiPolyTractFun` satisfies `IsTractabilityFun`. -/
theorem isTractabilityFun_algQuasiPolyTractFun :
    IsTractabilityFun (s := 1) algQuasiPolyTractFun :=
  isTractabilityFun_quasi_eq (fun x ↦ max 1 x) algQuasiPolyTractFun_def
    (fun x _ ↦ le_max_left 1 x) (fun _ _ _ _ hle ↦ max_le_max_left 1 hle)
    (tendsto_atTop_mono (fun x ↦ le_max_right 1 x) tendsto_id)
    fun _ _ ↦ (continuous_const.max continuous_id).continuousAt

section QuasiSolHelper

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

private lemma exists_isTractable_quasi_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {T : ℝ → ℕ+ → (Fin 1 → ℝ) → ℝ} (hT : IsTractabilityFun (s := 1) T)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) (B : ℝ → ℝ)
    (hTeq : ∀ x d (p : ℝ),
      T x d (fun _ : Fin 1 ↦ p) = Real.exp p * B x ^ (p * (1 + Real.log (d : ℝ))) * (d : ℝ) ^ p)
    (hTz : ∀ d (p : ℝ), 0 ≤ p →
      TZero (s := 1) T d (fun _ : Fin 1 ↦ p) = Real.exp p * (d : ℝ) ^ p) :
    (∃ p, IsTractable (s := 1) sol T p) ↔
      ∃ p ≥ (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, TailSummable (fun i ↦ (B (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹)
          (Nat.ceil (L * (d : ℝ) ^ p))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-p) * tailSum
          (fun i ↦ (B (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹)
          (Nat.ceil (L * (d : ℝ) ^ p))) := by
  rw [exists_isTractable_iff hT hcomp hpos]
  refine exists_fin1_iff _ (fun p hp ↦ ?_) (fun _ hpV ↦ ((tractSumCond_one_iff _ _ _).mp hpV).1)
  rw [tractSumCond_one_iff]
  have hterm : ∀ d : ℕ+, (fun i : ℕ+ ↦ (T (singVal sol d i)⁻¹ d (fun _ : Fin 1 ↦ p))⁻¹) =
      fun i : ℕ+ ↦ Real.exp (-p) * ((d : ℝ) ^ (-p) *
        (B (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹) := fun d ↦ funext fun i ↦ by
    rw [hTeq, mul_inv, mul_inv, Real.exp_neg, Real.rpow_neg (Nat.cast_nonneg d)]; ring
  simp only [(paramNonneg_fin1_iff (fun _ : Fin 1 ↦ p)).mpr hp, true_and,
    fun d ↦ hTz d p hp, hterm]
  refine (exists_congr fun L ↦ and_congr_right fun _ ↦ ?_).trans
    (exists_pos_ceil_mul_const (Real.exp_pos p) (fun d ↦ (d : ℝ) ^ p) fun N ↦
      (∀ d : ℕ+, TailSummable
        (fun i ↦ (B (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹) (N d)) ∧
      BddAbove (Set.range fun d : ℕ+ ↦ (d : ℝ) ^ (-p) * tailSum
        (fun i ↦ (B (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹) (N d)))
  refine and_congr (forall_congr' fun d ↦ ?_) ?_
  · rw [tailSummable_const_mul (Real.exp_pos (-p)).ne',
      tailSummable_const_mul (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) (-p)).ne']
  · simp_rw [tailSum_const_mul]; exact bddAbove_range_const_mul (Real.exp_pos (-p))

/-- Characterization of algebraic quasi-polynomial tractability (repaired with `\lambda_{i,d}^{-1}`
in the summand denominator). -/
theorem exists_isTractable_algQuasiPolyTractFun_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 1) sol algQuasiPolyTractFun p) ↔
      ∃ p ≥ (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, TailSummable
          (fun i ↦ (max 1 (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹)
          (Nat.ceil (L * (d : ℝ) ^ p))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          (d : ℝ) ^ (-p) * tailSum
            (fun i ↦ (max 1 (singVal sol d i)⁻¹ ^ (p * (1 + Real.log (d : ℝ))))⁻¹)
            (Nat.ceil (L * (d : ℝ) ^ p))) := by
  refine exists_isTractable_quasi_iff isTractabilityFun_algQuasiPolyTractFun hcomp hpos
    (fun x ↦ max 1 x) (fun x d p ↦ algQuasiPolyTractFun_eq x d (fun _ : Fin 1 ↦ p))
    fun d p hp ↦ ?_
  rw [TZero_algQuasiPolyTractFun d (p := fun _ : Fin 1 ↦ p) hp]
  simpa using exp_quasi_mul_eq zero_lt_one (Nat.cast_pos.mpr d.pos) p

end QuasiSolHelper

end Example5

/-! ### 6. Example 6: Exponential Quasi-Polynomial Tractability -/

section Example6

/-- Exponential quasi-polynomial tractability function
`T(x, d, p) = Real.exp (p * (1 + Real.log (max 1 (Real.log (1 + x)))) * (1 + Real.log d))`. -/
noncomputable def expQuasiPolyTractFun (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) : ℝ :=
  Real.exp (p 0 * (1 + Real.log (max 1 (Real.log (1 + x)))) * (1 + Real.log (d : ℝ)))

/-- Definitional formula for `expQuasiPolyTractFun`. -/
theorem expQuasiPolyTractFun_def (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    expQuasiPolyTractFun x d p =
      Real.exp (p 0 * (1 + Real.log (max 1 (Real.log (1 + x)))) * (1 + Real.log (d : ℝ))) := by
  rw [expQuasiPolyTractFun]

/-- Product-form expansion of `expQuasiPolyTractFun`. -/
theorem expQuasiPolyTractFun_eq (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    expQuasiPolyTractFun x d p =
      Real.exp (p 0) * max 1 (Real.log (1 + x)) ^ (p 0 * (1 + Real.log (d : ℝ))) *
        (d : ℝ) ^ (p 0) := by
  rw [expQuasiPolyTractFun_def]
  exact exp_quasi_mul_eq (zero_lt_one.trans_le (le_max_left _ _)) (Nat.cast_pos.mpr d.pos) (p 0)

/-- Small-error infimum limit `TZero expQuasiPolyTractFun d p = exp(p₀ * (1 + log d))` for
`0 ≤ p₀`. -/
theorem TZero_expQuasiPolyTractFun (d : ℕ+) {p : Fin 1 → ℝ} (hp : 0 ≤ p 0) :
    TZero (s := 1) expQuasiPolyTractFun d p = Real.exp (p 0 * (1 + Real.log (d : ℝ))) :=
  TZero_quasi_eq (fun x ↦ max 1 (Real.log (1 + x))) expQuasiPolyTractFun_def
    (fun _ _ ↦ le_max_left _ _) max_one_log_two_eq d hp

/-- `expQuasiPolyTractFun` satisfies `IsTractabilityFun`. -/
theorem isTractabilityFun_expQuasiPolyTractFun :
    IsTractabilityFun (s := 1) expQuasiPolyTractFun := by
  refine isTractabilityFun_quasi_eq (fun x ↦ max 1 (Real.log (1 + x))) expQuasiPolyTractFun_def
    (fun _ _ ↦ le_max_left _ _) (fun _ hx₁ _ _ hle ↦ max_le_max_left 1
      (Real.log_le_log (by linarith [Set.mem_Ioi.mp hx₁]) (by linarith)))
    (tendsto_atTop_mono (fun x ↦ le_max_right 1 _)
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)))
    fun x hx ↦ ?_
  have h1 : ContinuousAt (fun t : ℝ ↦ 1 + t) x := (continuous_const.add continuous_id).continuousAt
  exact continuousAt_const.max (h1.log (by linarith))

section Example6Sol

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- Characterization of exponential quasi-polynomial tractability. -/
theorem exists_isTractable_expQuasiPolyTractFun_iff
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    (∃ p, IsTractable (s := 1) sol expQuasiPolyTractFun p) ↔
      ∃ p ≥ (0 : ℝ), ∃ L > (0 : ℝ),
        (∀ d : ℕ+, TailSummable
          (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ (p * (1 + Real.log (d : ℝ))))⁻¹)
          (Nat.ceil (L * (d : ℝ) ^ p))) ∧
        BddAbove (Set.range fun d : ℕ+ ↦
          (d : ℝ) ^ (-p) * tailSum
            (fun i ↦ (max 1 (Real.log (1 + (singVal sol d i)⁻¹)) ^ (p * (1 + Real.log (d : ℝ))))⁻¹)
            (Nat.ceil (L * (d : ℝ) ^ p))) := by
  refine exists_isTractable_quasi_iff isTractabilityFun_expQuasiPolyTractFun hcomp hpos
    (fun x ↦ max 1 (Real.log (1 + x)))
    (fun x d p ↦ expQuasiPolyTractFun_eq x d (fun _ : Fin 1 ↦ p)) fun d p hp ↦ ?_
  rw [TZero_expQuasiPolyTractFun d (p := fun _ : Fin 1 ↦ p) hp]
  simpa using exp_quasi_mul_eq zero_lt_one (Nat.cast_pos.mpr d.pos) p

end Example6Sol

end Example6

/-! ### 7. Concrete Intended-Domain Witness (`geoDiagSol`) -/

section ConcreteWitness

private lemma geoWeight_pos (n : ℕ) : 0 < (2 : ℝ) ^ (-((n : ℝ) + 1)) :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma geoWeight_bdd : ∃ C : ℝ, ∀ n : ℕ, |(2 : ℝ) ^ (-((n : ℝ) + 1))| ≤ C :=
  ⟨1, fun n ↦ by
    rw [abs_of_pos (geoWeight_pos n)]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)⟩

private lemma geoWeight_anti : Antitone (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) :=
  fun _ _ hmn ↦ Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith [(Nat.cast_le.mpr hmn : (_ : ℝ) ≤ _)])

private lemma geoWeight_tendsto : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
    ext n; rw [show -((n : ℝ) + 1) = -(((n + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
  rw [heq]; exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- Concrete diagonal compact operator sequence on `ℓ²(ℕ, ℝ)` with singular values
`λ_{i, d} = 2 ^ (-i)`. -/
noncomputable def geoDiagSol (_d : ℕ+) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOp (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) geoWeight_bdd

/-- Definitional formula for `geoDiagSol`. -/
theorem geoDiagSol_def (d : ℕ+) :
    geoDiagSol d = diagOp (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1)))
      ⟨1, fun n ↦ by
        rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)⟩ := by rw [geoDiagSol]

/-- Every `geoDiagSol d` is a compact linear operator. -/
theorem isCompactOperator_geoDiagSol (d : ℕ+) : IsCompactOperator (geoDiagSol d) := by
  rw [geoDiagSol_def]; exact isCompactOperator_diagOp _ geoWeight_tendsto

/-- Every `geoDiagSol d` has infinitely many strictly positive approximation numbers. -/
theorem infinite_pos_singularValue_geoDiagSol (d : ℕ+) :
    Set.Infinite {n : ℕ | 0 < (geoDiagSol d).singularValue n} := by
  rw [geoDiagSol_def]; exact infinite_pos_singularValue_diagOp _ geoWeight_pos

/-- The `1`-indexed singular values of `geoDiagSol` satisfy `singVal geoDiagSol d i = 2 ^ (-i)`. -/
theorem singVal_geoDiagSol (d i : ℕ+) : singVal geoDiagSol d i = (2 : ℝ) ^ (-(i : ℝ)) := by
  rw [singVal_def, geoDiagSol_def,
    singularValue_diagOp _ (fun n ↦ (geoWeight_pos n).le) geoWeight_anti]
  congr 1; rw [Nat.cast_sub i.pos, Nat.cast_one]; linarith

/-- `geoDiagSol` is strongly exponentially polynomially tractable with exponent `p = 2`. -/
theorem isStronglyTractable_geoDiagSol_expStrongPoly :
    IsStronglyTractable (s := 1) geoDiagSol expStrongPolyTractFun (fun _ ↦ 2) := by
  refine isStronglyTractable_of_strongTractSumCond
    isTractabilityFun_expStrongPolyTractFun.toIsBaseTractabilityFun
    isCompactOperator_geoDiagSol infinite_pos_singularValue_geoDiagSol (p := fun _ : Fin 1 ↦ 2) ?_
  rw [strongTractSumCond_one_iff]
  refine ⟨(paramNonneg_fin1_iff (fun _ : Fin 1 ↦ 2)).mpr (by norm_num), 1, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdom : Summable fun i : ℕ+ ↦ ((Real.log 2) ^ 2)⁻¹ * ((i : ℝ) ^ (2 : ℝ))⁻¹ :=
    ((Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective PNat.coe_injective).mul_left _
  have hterm_nn : ∀ d i : ℕ+, 0 ≤ (expStrongPolyTractFun (singVal geoDiagSol d i)⁻¹ 1
      (fun _ : Fin 1 ↦ 2))⁻¹ := fun d i ↦ by
    rw [expStrongPolyTractFun_def]
    exact (inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _)).le
  have hterm_le : ∀ d i : ℕ+, (expStrongPolyTractFun (singVal geoDiagSol d i)⁻¹ 1
      (fun _ : Fin 1 ↦ 2))⁻¹ ≤ ((Real.log 2) ^ 2)⁻¹ * ((i : ℝ) ^ (2 : ℝ))⁻¹ := fun d i ↦ by
    rw [expStrongPolyTractFun_def, singVal_geoDiagSol, ← Real.rpow_neg zero_le_two, neg_neg,
      Real.rpow_natCast]
    have hlog_ge : (i : ℝ) * Real.log 2 ≤ Real.log (1 + (2 : ℝ) ^ (i : ℕ)) := by
      have h1 := Real.log_le_log (pow_pos zero_lt_two (i : ℕ))
        (by linarith : (2 : ℝ) ^ (i : ℕ) ≤ 1 + (2 : ℝ) ^ (i : ℕ))
      rwa [Real.log_pow] at h1
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast i.pos
    have hmul_pos : 0 < (i : ℝ) * Real.log 2 := mul_pos hi_pos hlog2_pos
    refine (inv_anti₀ (Real.rpow_pos_of_pos hmul_pos _) (Real.rpow_le_rpow hmul_pos.le
      (hlog_ge.trans (le_max_right _ _)) (by norm_num))).trans_eq ?_
    rw [Real.mul_rpow hi_pos.le hlog2_pos.le, mul_inv, mul_comm, Real.rpow_two]
  have hsum : ∀ d : ℕ+, TailSummable
      (fun i ↦ (expStrongPolyTractFun (singVal geoDiagSol d i)⁻¹ 1 (fun _ : Fin 1 ↦ 2))⁻¹)
      ((1 : ℕ+) : ℕ) := fun d ↦ by
    rw [PNat.val_ofNat, tailSummable_one]
    exact Summable.of_nonneg_of_le (hterm_nn d) (hterm_le d) hdom
  refine ⟨hsum, ∑' i : ℕ+, ((Real.log 2) ^ 2)⁻¹ * ((i : ℝ) ^ (2 : ℝ))⁻¹, fun _ ⟨d, h⟩ ↦ ?_⟩
  dsimp only at h; rw [← h, PNat.val_ofNat, tailSum_one]
  exact (Summable.of_nonneg_of_le (hterm_nn d) (hterm_le d) hdom).tsum_le_tsum (hterm_le d) hdom

/-- `geoDiagSol` is algebraically polynomially tractable with exponent `(1, 0)`. -/
theorem isTractable_geoDiagSol_algPoly :
    IsTractable (s := 2) geoDiagSol algPolyTractFun (Fin.cases 1 (fun _ ↦ 0)) := by
  have heq_vec : (Fin.cases 1 (fun _ ↦ 0) : Fin 2 → ℝ) = vec2 1 0 := by ext j; fin_cases j <;> rfl
  change IsTractable (s := 2) geoDiagSol algPolyTractFun (Fin.cases 1 (fun _ ↦ 0) : Fin 2 → ℝ)
  rw [heq_vec]; refine isTractable_of_tractSumCond
    isTractabilityFun_algPolyTractFun.toIsBaseTractabilityFun isCompactOperator_geoDiagSol
    infinite_pos_singularValue_geoDiagSol ?_
  rw [tractSumCond_algPolyTractFun_iff infinite_pos_singularValue_geoDiagSol zero_le_one le_rfl]
  refine ⟨1, zero_lt_one, ?_⟩
  have hterm : ∀ d : ℕ+, (fun i : ℕ+ ↦ min 1 (singVal geoDiagSol d i ^ (1 : ℝ))) =
      fun i : ℕ+ ↦ (1 / 2 : ℝ) ^ (i : ℕ) := fun d ↦ funext fun i ↦ by
    rw [singVal_geoDiagSol, Real.rpow_one, show (2 : ℝ) ^ (-(i : ℝ)) = (1 / 2 : ℝ) ^ (i : ℕ) by
      rw [← Real.rpow_natCast, Real.rpow_neg zero_le_two, one_div, Real.inv_rpow (by positivity),
        Real.rpow_natCast]]; exact min_eq_right (pow_le_one₀ (by positivity) (by norm_num))
  have hdom : Summable fun i : ℕ+ ↦ (1 / 2 : ℝ) ^ (i : ℕ) :=
    summable_geometric_two.comp_injective PNat.coe_injective
  simp_rw [hterm, neg_zero, Real.rpow_zero, mul_one, Nat.ceil_one, tailSummable_one, tailSum_one,
    one_mul]
  exact ⟨fun _ ↦ hdom, ⟨∑' i : ℕ+, (1 / 2 : ℝ) ^ (i : ℕ), fun _ ⟨_, h⟩ ↦ h ▸ le_rfl⟩⟩

/-- `geoDiagSol` is algebraically quasi-polynomially tractable with parameter `p = 1`. -/
theorem isTractable_geoDiagSol_algQuasiPoly :
    IsTractable (s := 1) geoDiagSol algQuasiPolyTractFun (fun _ ↦ 1) := by
  obtain ⟨_, C, hC, hbound⟩ := (isTractable_def (s := 2) _ _ _).mp isTractable_geoDiagSol_algPoly
  refine (isTractable_def (s := 1) geoDiagSol algQuasiPolyTractFun (fun _ : Fin 1 ↦ 1)).mpr
    ⟨(paramNonneg_fin1_iff (fun _ : Fin 1 ↦ 1)).mpr zero_le_one, C, hC, fun ε d hε ↦ ?_⟩
  refine (hbound ε d hε).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [show (Fin.cases 1 (fun _ ↦ 0) : Fin 2 → ℝ) = vec2 1 0 by ext j; fin_cases j <;> rfl,
    algPolyTractFun_def, algQuasiPolyTractFun_eq, vec2_zero, vec2_one, Real.rpow_one,
    Real.rpow_zero, mul_one]
  have hm : 1 ≤ max 1 ε⁻¹ := le_max_left 1 ε⁻¹
  have hlog_d : 1 ≤ 1 * (1 + Real.log (d : ℝ)) := by
    linarith [Real.log_nonneg (by exact_mod_cast d.pos : (1 : ℝ) ≤ (d : ℝ))]
  have hpow : max 1 ε⁻¹ ≤ 1 * max 1 ε⁻¹ ^ (1 * (1 + Real.log (d : ℝ))) * 1 := by
    simpa only [one_mul, mul_one] using
      (by conv_lhs => rw [← Real.rpow_one (max 1 ε⁻¹)]
          exact Real.rpow_le_rpow_of_exponent_le hm hlog_d :
        max 1 ε⁻¹ ≤ max 1 ε⁻¹ ^ (1 * (1 + Real.log (d : ℝ))))
  refine hpow.trans ?_; rw [Real.rpow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one)
    (Real.rpow_nonneg (zero_le_one.trans hm) _)) (by exact_mod_cast d.pos) zero_le_one
    (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg (zero_le_one.trans hm) _))

end ConcreteWitness

end Papers.arxiv_2310_17777
