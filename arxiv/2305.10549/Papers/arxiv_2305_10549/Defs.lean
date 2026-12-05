module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Yanina Shkel, Marios
   Kountouris, "Indirect Rate Distortion Functions with $f$-Separable Distortion Criterion",
   arXiv:2305.10549 (v1), https://arxiv.org/abs/2305.10549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Operational
public import PaperLib.InformationTheory.RateDistortion.IndirectReduction
public import PaperLib.InformationTheory.RateDistortion.Geometry
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Problem Formulation & $f$-Separable Rate-Distortion Definitions

Formalizes Section II of Stavrou, Shkel, and Kountouris (`arXiv:2305.10549v1`), introducing:
- the non-negative inverse `fInvOnNonneg` of a continuous strictly increasing distortion generator
  `f : ℝ → ℝ` on `[0, ∞)`,
- the $f$-separable $n$-letter block distortion `fSepDist` (Eq. (3)),
- single-letter and $n$-letter noisy and direct lossy source codes (Definition 1 & Remark 1),
- operational average and excess-distortion achievability predicates (Definition 2, together with
  the literal block-error predicate `IsPaperIndirectBlockErrorAchievable` from Definition 2(2)),
- indirect and direct $f$-separable rate-distortion functions `fSepIndirectRDF`,
  `fSepIndirectExcessRDF`, `fSepDirectRDF`, `fSepDirectExcessRDF` (Definitions 3 & 4), and
- the amended distortion functions `barDist`, `tildeDist`, and `hatDist`
  (Remark 2 & Eqs. (16)–(18)).
-/

namespace Papers.arxiv_2305_10549

open Filter InformationTheory Set
open scoped Topology

public section

/-! ### Non-negative inverse of a continuous strictly increasing generator `f` -/

/-- Right-continuous generalized inverse of `f : ℝ → ℝ` restricted to `[0, ∞)`:
`f⁻¹(y) := sup {t ≥ 0 : f(t) ≤ y}`. When `f` is continuous and strictly increasing on `[0, ∞)`,
`f(fInvOnNonneg f y) = y` for every `y` in the image `f([0, ∞))`. -/
noncomputable def fInvOnNonneg (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ f t ≤ y}

theorem fInvOnNonneg_def (f : ℝ → ℝ) (y : ℝ) :
    fInvOnNonneg f y = sSup {t : ℝ | 0 ≤ t ∧ f t ≤ y} := by
  unfold fInvOnNonneg; rfl

private lemma fInvOnNonneg_set_nonempty {f : ℝ → ℝ} {y : ℝ} (h0 : f 0 ≤ y) :
    {t : ℝ | 0 ≤ t ∧ f t ≤ y}.Nonempty :=
  ⟨0, le_rfl, h0⟩

private lemma fInvOnNonneg_set_bddAbove {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    {y M : ℝ} (hM0 : 0 ≤ M) (hMy : y ≤ f M) :
    BddAbove {t : ℝ | 0 ≤ t ∧ f t ≤ y} := by
  refine ⟨M, fun t ht ↦ ?_⟩
  exact (hf_mono.le_iff_le ht.1 hM0).mp (ht.2.trans hMy)

/-- If `f 0 ≤ y` and `y ≤ f M` for some `M ≥ 0` with `f` strictly increasing on `[0, ∞)`,
then `0 ≤ fInvOnNonneg f y`. -/
theorem fInvOnNonneg_nonneg {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    {y : ℝ} (h0 : f 0 ≤ y) (hM : ∃ M : ℝ, 0 ≤ M ∧ y ≤ f M) :
    0 ≤ fInvOnNonneg f y := by
  obtain ⟨M, hM0, hMy⟩ := hM
  rw [fInvOnNonneg_def]
  exact le_csSup (fInvOnNonneg_set_bddAbove hf_mono hM0 hMy) ⟨le_rfl, h0⟩

/-- If `f 0 ≤ y` and `y ≤ f M` for some `M ≥ 0` with `f` strictly increasing on `[0, ∞)`,
then `fInvOnNonneg f y ≤ M`. -/
theorem fInvOnNonneg_le_of_le_apply {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    {y M : ℝ} (h0 : f 0 ≤ y) (hM0 : 0 ≤ M) (hMy : y ≤ f M) :
    fInvOnNonneg f y ≤ M := by
  rw [fInvOnNonneg_def]
  exact csSup_le (fInvOnNonneg_set_nonempty h0) fun t ht ↦
    (hf_mono.le_iff_le ht.1 hM0).mp (ht.2.trans hMy)

/-- Intermediate-value inversion on `[0, ∞)`: if `f` is continuous and strictly increasing on
`[0, ∞)` and `f 0 ≤ y ≤ f M` for some `M ≥ 0`, then `f (fInvOnNonneg f y) = y`. -/
theorem f_fInvOnNonneg_eq {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {y : ℝ} (h0 : f 0 ≤ y)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ y ≤ f M) :
    f (fInvOnNonneg f y) = y := by
  obtain ⟨M, hM0, hMy⟩ := hM
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ f t ≤ y}
  have hS_ne : S.Nonempty := fInvOnNonneg_set_nonempty h0
  have hS_bdd : BddAbove S := fInvOnNonneg_set_bddAbove hf_mono hM0 hMy
  have hS_sub : S ⊆ Ici 0 := fun _ ht ↦ ht.1
  let t₀ : ℝ := sSup S
  have ht₀_nn : 0 ≤ t₀ := le_csSup hS_bdd ⟨le_rfl, h0⟩
  have hft₀_le : f t₀ ≤ y := by
    have hcl : t₀ ∈ closure S := csSup_mem_closure hS_ne hS_bdd
    have : (nhdsWithin t₀ S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact isClosed_Iic.mem_of_tendsto
      ((hf_cont t₀ ht₀_nn).mono_left (nhdsWithin_mono _ hS_sub))
      (eventually_nhdsWithin_of_forall fun _ ht ↦ ht.2)
  refine le_antisymm hft₀_le ?_
  by_contra hlt
  push Not at hlt
  have hft₀_lt : f t₀ < y := hlt
  have ht₀_lt_M : t₀ < M := (hf_mono.lt_iff_lt ht₀_nn hM0).mp (hft₀_lt.trans_le hMy)
  have hIcc_sub : Icc t₀ M ⊆ Ici 0 := fun _ ht ↦ ht₀_nn.trans ht.1
  have hy_mem : y ∈ Icc (f t₀) (f M) := ⟨hft₀_lt.le, hMy⟩
  obtain ⟨t₁, ht₁_mem, hft₁⟩ :=
    intermediate_value_Icc ht₀_lt_M.le (hf_cont.mono hIcc_sub) hy_mem
  have ht₀_lt_t₁ : t₀ < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1 fun heq ↦ ?_
    rw [heq, hft₁] at hft₀_lt
    exact lt_irrefl _ hft₀_lt
  have ht₁_S : t₁ ∈ S := ⟨ht₀_nn.trans ht₁_mem.1, hft₁.le⟩
  exact not_le_of_gt ht₀_lt_t₁ (le_csSup hS_bdd ht₁_S)

/-- Left-inverse identity on `[0, ∞)`: `fInvOnNonneg f (f t) = t` for every `t ≥ 0`. -/
theorem fInvOnNonneg_f_eq {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    fInvOnNonneg f (f t) = t := by
  have h0 : f 0 ≤ f t := hf_mono.monotoneOn le_rfl ht ht
  have hM : ∃ M : ℝ, 0 ≤ M ∧ f t ≤ f M := ⟨t, ht, le_rfl⟩
  have hnn : 0 ≤ fInvOnNonneg f (f t) := fInvOnNonneg_nonneg hf_mono h0 hM
  exact hf_mono.injOn hnn ht (f_fInvOnNonneg_eq hf_cont hf_mono h0 hM)

/-- Order characterization of `fInvOnNonneg`: for `D ≥ 0` and `y` in the image of `[0, ∞)` under
`f`, `fInvOnNonneg f y ≤ D ↔ y ≤ f D`. -/
theorem fInvOnNonneg_le_iff {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {y D : ℝ} (h0 : f 0 ≤ y)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ y ≤ f M) (hD : 0 ≤ D) :
    fInvOnNonneg f y ≤ D ↔ y ≤ f D := by
  have hnn : 0 ≤ fInvOnNonneg f y := fInvOnNonneg_nonneg hf_mono h0 hM
  have heq : f (fInvOnNonneg f y) = y := f_fInvOnNonneg_eq hf_cont hf_mono h0 hM
  conv_rhs => rw [← heq]
  exact (hf_mono.le_iff_le hnn hD).symm

/-- Strict order characterization of `fInvOnNonneg`: for `D ≥ 0` and `y` in the image of `[0, ∞)`
under `f`, `D < fInvOnNonneg f y ↔ f D < y`. -/
theorem lt_fInvOnNonneg_iff {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {y D : ℝ} (h0 : f 0 ≤ y)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ y ≤ f M) (hD : 0 ≤ D) :
    D < fInvOnNonneg f y ↔ f D < y := by
  rw [← not_le, ← not_le, fInvOnNonneg_le_iff hf_cont hf_mono h0 hM hD]

/-- For the identity generator `id : ℝ → ℝ`, `fInvOnNonneg id y = y` for every `y ≥ 0`. -/
theorem fInvOnNonneg_id_eq {y : ℝ} (hy : 0 ≤ y) : fInvOnNonneg id y = y :=
  fInvOnNonneg_f_eq continuousOn_id (fun _ _ _ _ h ↦ h) hy

/-! ### `$f$-Separable Block Distortion` (Eq. (3)) -/

/-- **$f$-separable $n$-letter distortion measure** (Stavrou–Shkel–Kountouris Eq. (3), following
Shkel–Verdú 2018 Definition 1):
`d_f^n(x^n, \hat{x}^n) = f⁻¹((1/n) ∑_{i=1}^n f(d(x_i, \hat{x}_i)))` for `n ≥ 1` (and `0` at
`n = 0`). -/
noncomputable def fSepDist {X Y : Type*} (f : ℝ → ℝ) (d : X → Y → ℝ) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  if n = 0 then 0
  else fInvOnNonneg f ((∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ))

theorem fSepDist_def {X Y : Type*} (f : ℝ → ℝ) (d : X → Y → ℝ) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    fSepDist f d n x y =
      if n = 0 then 0
      else fInvOnNonneg f ((∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ)) := by
  unfold fSepDist; rfl

@[simp]
theorem fSepDist_zero {X Y : Type*} (f : ℝ → ℝ) (d : X → Y → ℝ)
    (x : Fin 0 → X) (y : Fin 0 → Y) :
    fSepDist f d 0 x y = 0 := by
  simp [fSepDist_def]

private lemma avg_f_dist_bounds {X Y : Type*} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ a b, 0 ≤ d a b)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) (y : Fin n → Y) :
    f 0 ≤ (∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ) ≤ f M := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : f 0 ≤ (∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    calc f 0 * (n : ℝ)
        = ∑ _i : Fin n, f 0 := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, f (d (x i) (y i)) :=
          Finset.sum_le_sum fun i _ ↦ hf_mono.monotoneOn le_rfl (hd _ _) (hd _ _)
  let i₀ : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ d (x i) (y i)
  have hM_ge : ∀ i : Fin n, d (x i) (y i) ≤ M := fun i ↦
    Finset.le_sup' (fun j : Fin n ↦ d (x j) (y j)) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := (hd (x i₀) (y i₀)).trans (hM_ge i₀)
  have hhigh : (∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ) ≤ f M := by
    rw [div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, f (d (x i) (y i))
        ≤ ∑ _i : Fin n, f M :=
          Finset.sum_le_sum fun i _ ↦ hf_mono.monotoneOn (hd _ _) hM0 (hM_ge i)
      _ = f M * (n : ℝ) := by simp [mul_comm]
  exact ⟨hlow, M, hM0, hhigh⟩

/-- Applying `f` to `fSepDist f d n x y` recovers the $n$-letter average of `f ∘ d` for `n ≥ 1`. -/
theorem f_fSepDist_eq {X Y : Type*} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ a b, 0 ≤ d a b)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) (y : Fin n → Y) :
    f (fSepDist f d n x y) = (∑ i : Fin n, f (d (x i) (y i))) / (n : ℝ) := by
  have hn_ne : n ≠ 0 := by omega
  simp only [fSepDist_def, hn_ne, ↓reduceIte]
  obtain ⟨h0, hM⟩ := avg_f_dist_bounds hf_mono hd hn x y
  exact f_fInvOnNonneg_eq hf_cont hf_mono h0 hM

/-- `fSepDist f d n x y` is non-negative for all `n` when `d ≥ 0` and `f` is continuous and
strictly increasing on `[0, ∞)`. -/
theorem fSepDist_nonneg {X Y : Type*} {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    {d : X → Y → ℝ} (hd : ∀ a b, 0 ≤ d a b) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ fSepDist f d n x y := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp only [fSepDist_def, hn0, ↓reduceIte]
    obtain ⟨h0, hM⟩ := avg_f_dist_bounds hf_mono hd (Nat.one_le_iff_ne_zero.mpr hn0) x y
    exact fInvOnNonneg_nonneg hf_mono h0 hM

/-- Key distortion-threshold equivalence for `n ≥ 1` and `D ≥ 0`:
`d_f^n(x^n, y^n) ≤ D ↔ (1/n) ∑_i f(d(x_i, y_i)) ≤ f(D)`. -/
theorem fSepDist_le_iff {X Y : Type*} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ a b, 0 ≤ d a b)
    {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 0 ≤ D) (x : Fin n → X) (y : Fin n → Y) :
    fSepDist f d n x y ≤ D ↔ separableBlockDistortion n (fun a b ↦ f (d a b)) x y ≤ f D := by
  have hn_ne : n ≠ 0 := by omega
  simp only [fSepDist_def, hn_ne, ↓reduceIte, separableBlockDistortion_def]
  obtain ⟨h0, hM⟩ := avg_f_dist_bounds hf_mono hd hn x y
  exact fInvOnNonneg_le_iff hf_cont hf_mono h0 hM hD

/-- Strict excess-distortion event equivalence for `n ≥ 1` and `D ≥ 0`:
`D < d_f^n(x^n, y^n) ↔ f(D) < (1/n) ∑_i f(d(x_i, y_i))`. -/
theorem lt_fSepDist_iff {X Y : Type*} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ a b, 0 ≤ d a b)
    {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 0 ≤ D) (x : Fin n → X) (y : Fin n → Y) :
    D < fSepDist f d n x y ↔ f D < separableBlockDistortion n (fun a b ↦ f (d a b)) x y := by
  rw [← not_le, ← not_le, fSepDist_le_iff hf_cont hf_mono hd hn hD]

/-- For `f = id` and non-negative `d`, `fSepDist id d n x y = separableBlockDistortion n d x y`. -/
theorem fSepDist_id_eq_separableBlockDistortion {X Y : Type*} {d : X → Y → ℝ}
    (hd : ∀ a b, 0 ≤ d a b) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    fSepDist id d n x y = separableBlockDistortion n d x y := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp only [fSepDist_def, hn0, ↓reduceIte, separableBlockDistortion_def]
    have hnn : 0 ≤ (∑ i : Fin n, d (x i) (y i)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ hd _ _) (Nat.cast_nonneg n)
    exact fInvOnNonneg_id_eq hnn

/-- Uniform upper bound: if `0 ≤ d a b ≤ Δ` for all `(a, b)` with `0 ≤ Δ`, then
`fSepDist f d n x y ≤ Δ` for all `n, x, y`. -/
theorem fSepDist_le_const {X Y : Type*} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ a b, 0 ≤ d a b)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdΔ : ∀ a b, d a b ≤ Δ) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    fSepDist f d n x y ≤ Δ := by
  by_cases hn0 : n = 0
  · subst hn0; simpa using hΔ
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [fSepDist_le_iff hf_cont hf_mono hd hn hΔ]
    exact separableBlockDistortion_le_const hn (fun a b ↦
      hf_mono.monotoneOn (hd a b) hΔ (hdΔ a b)) x y

/-! ### Definition 1 & Remark 1: Noisy and Direct Lossy Source Codes -/

/-- **Definition 1(1)**: an `(M, D)`-noisy lossy source code
on `(𝒳, 𝒵, \hat{𝒳}, d)` satisfies `D ≥ 0` and `𝔼[d(x, g^D(f^E(z)))] ≤ D`. -/
def IsNoisyAvgCode {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (d : X → Y → ℝ) (_M : ℕ) (D : ℝ) (C : LossySourceCode Z Y 1 _M) : Prop :=
  0 ≤ D ∧ indirectAvgDistortion p (fun x y ↦ d (x 0) (y 0)) C ≤ D

/-- **Definition 1(2)**: an `(M, D, ε)`-noisy lossy source code
on `(𝒳, 𝒵, \hat{𝒳}, d)` satisfies `ε ∈ [0, 1)`, `D ≥ 0`, and `ℙ[d(x, g^D(f^E(z))) > D] ≤ ε`. -/
def IsNoisyExcessCode {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (d : X → Y → ℝ) (_M : ℕ) (D eps : ℝ) (C : LossySourceCode Z Y 1 _M) : Prop :=
  0 ≤ eps ∧ eps < 1 ∧ 0 ≤ D ∧ indirectExcessProb p (fun x y ↦ d (x 0) (y 0)) D C ≤ eps

/-- **Definition 1(3)**: an `(n, M, D)`-noisy lossy source code
on `(𝒳^n, 𝒵^n, \hat{𝒳}^n, d^n)` satisfies `n ≥ 1`, `D ≥ 0`, and `𝔼[d^n(x^n, \hat{x}^n)] ≤ D`. -/
def IsNLetterNoisyAvgCode {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (n M : ℕ) (D : ℝ)
    (C : LossySourceCode Z Y n M) : Prop :=
  1 ≤ n ∧ 0 ≤ D ∧ indirectAvgDistortion p (dSeq n) C ≤ D

/-- **Definition 1(4)**: an `(n, M, D, ε)`-noisy lossy source
code on `(𝒳^n, 𝒵^n, \hat{𝒳}^n, d^n)` satisfies `n ≥ 1`, `ε ∈ [0, 1)`, `D ≥ 0`, and
`ℙ[d^n(x^n, \hat{x}^n) > D] ≤ ε`. -/
def IsNLetterNoisyExcessCode {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (n M : ℕ) (D eps : ℝ)
    (C : LossySourceCode Z Y n M) : Prop :=
  1 ≤ n ∧ 0 ≤ eps ∧ eps < 1 ∧ 0 ≤ D ∧ indirectExcessProb p (dSeq n) D C ≤ eps

/-- **Remark 1(1)**: an `(M, D)`-direct (noiseless) lossy source code on `(𝒳, \hat{𝒳}, d)`. -/
def IsDirectAvgCode {X Y : Type*} [Fintype X] (q : PMF X) (d : X → Y → ℝ)
    (_M : ℕ) (D : ℝ) (C : LossySourceCode X Y 1 _M) : Prop :=
  0 ≤ D ∧ directAvgDistortion q (fun x y ↦ d (x 0) (y 0)) C ≤ D

/-- **Remark 1(2)**: an `(M, D, ε)`-direct (noiseless) lossy source code on `(𝒳, \hat{𝒳}, d)`. -/
def IsDirectExcessCode {X Y : Type*} [Fintype X] (q : PMF X) (d : X → Y → ℝ)
    (_M : ℕ) (D eps : ℝ) (C : LossySourceCode X Y 1 _M) : Prop :=
  0 ≤ eps ∧ eps < 1 ∧ 0 ≤ D ∧ directExcessProb q (fun x y ↦ d (x 0) (y 0)) D C ≤ eps

/-- **Remark 1(3)**: an `(n, M, D)`-direct (noiseless) lossy source code on
`(𝒳^n, \hat{𝒳}^n, d^n)`. -/
def IsNLetterDirectAvgCode {X Y : Type*} [Fintype X] (q : PMF X)
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (n M : ℕ) (D : ℝ)
    (C : LossySourceCode X Y n M) : Prop :=
  1 ≤ n ∧ 0 ≤ D ∧ directAvgDistortion q (dSeq n) C ≤ D

/-- **Remark 1(4)**: an `(n, M, D, ε)`-direct (noiseless) lossy source code on
`(𝒳^n, \hat{𝒳}^n, d^n)`. -/
def IsNLetterDirectExcessCode {X Y : Type*} [Fintype X] (q : PMF X)
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (n M : ℕ) (D eps : ℝ)
    (C : LossySourceCode X Y n M) : Prop :=
  1 ≤ n ∧ 0 ≤ eps ∧ eps < 1 ∧ 0 ≤ D ∧ directExcessProb q (dSeq n) D C ≤ eps

/-- **Remark 1 reduction**: noiseless `(n, M, D)`-codes are identical to noisy `(n, M, D)`-codes
under the diagonal joint distribution `diagPMF q` (`x = z` almost surely). -/
theorem isNLetterDirectAvgCode_iff_isNLetterNoisyAvgCode_diagPMF {X Y : Type*} [Fintype X]
    (q : PMF X) (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (n M : ℕ) (D : ℝ)
    (C : LossySourceCode X Y n M) :
    IsNLetterDirectAvgCode q dSeq n M D C ↔ IsNLetterNoisyAvgCode (diagPMF q) dSeq n M D C := by
  simp [IsNLetterDirectAvgCode, IsNLetterNoisyAvgCode,
    directAvgDistortion_eq_indirectAvgDistortion_diagPMF]

/-- **Remark 1 reduction**: noiseless `(n, M, D, ε)`-codes are identical to noisy
`(n, M, D, ε)`-codes under `diagPMF q`. -/
theorem isNLetterDirectExcessCode_iff_isNLetterNoisyExcessCode_diagPMF {X Y : Type*} [Fintype X]
    (q : PMF X) (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (n M : ℕ) (D eps : ℝ)
    (C : LossySourceCode X Y n M) :
    IsNLetterDirectExcessCode q dSeq n M D eps C ↔
      IsNLetterNoisyExcessCode (diagPMF q) dSeq n M D eps C := by
  simp [IsNLetterDirectExcessCode, IsNLetterNoisyExcessCode,
    directExcessProb_eq_indirectExcessProb_diagPMF]

/-! ### Definition 2: Achievability (Average, Excess-Distortion, and Literal Block-Error) -/

/-- **Definition 2(1)**: `(R, D)` is indirectly achievable under the
average distortion criterion for `(p, {d^n})`. -/
def IsPaperIndirectAvgAchievable {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  IsIndirectAvgAchievable p dSeq R D

theorem isPaperIndirectAvgAchievable_def {X Z Y : Type*} [Fintype X] [Fintype Z]
    (p : PMF (X × Z)) (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsPaperIndirectAvgAchievable p dSeq R D ↔ IsIndirectAvgAchievable p dSeq R D := by
  unfold IsPaperIndirectAvgAchievable; rfl

/-- **Definition 2(2)** (`\label{def:achievability}`, corrected excess-distortion event):
`(R, D)` is indirectly excess-distortion achievable for `(p, {d^n})` when for every `γ > 0` there
is a sequence of codes `(n, M_n)` with `limsup (1/n) log M_n ≤ R` and
`ℙ[d^n(x^n, g^D(f^E(z^n))) > D + γ] → 0`. -/
def IsPaperIndirectExcessAchievable {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  IsIndirectExcessAchievable p dSeq R D

theorem isPaperIndirectExcessAchievable_def {X Z Y : Type*} [Fintype X] [Fintype Z]
    (p : PMF (X × Z)) (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsPaperIndirectExcessAchievable p dSeq R D ↔ IsIndirectExcessAchievable p dSeq R D := by
  unfold IsPaperIndirectExcessAchievable; rfl

/-- **Literal wording of Definition 2(2)** (`\label{def:achievability}`, line 269 of
`isit_2023_final_v1.tex`): replaces the excess-distortion probability
`ℙ[d^n(x^n, \hat{x}^n) > D + γ]` with the exact sequence-mismatch probability
`ε_n = ℙ[x^n ≠ g^D(f^E(z^n))]`. -/
def IsPaperIndirectBlockErrorAchievable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]
    (p : PMF (X × Z)) (R _D : ℝ) : Prop :=
  ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z X n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n) ∧
    Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
      (R : EReal) ∧
    Tendsto (fun n : ℕ ↦
      ∑ w : Fin n → X × Z,
        if (fun i : Fin n ↦ (w i).1) ≠ (C n).reconstruct (fun i : Fin n ↦ (w i).2) then
          (iidProdLaw n p w).toReal
        else 0)
      atTop (nhds 0)

theorem isPaperIndirectBlockErrorAchievable_def {X Z : Type*} [Fintype X] [Fintype Z]
    [DecidableEq X] (p : PMF (X × Z)) (R D : ℝ) :
    IsPaperIndirectBlockErrorAchievable p R D ↔
      ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z X n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n) ∧
        Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
          (R : EReal) ∧
        Tendsto (fun n : ℕ ↦
          ∑ w : Fin n → X × Z,
            if (fun i : Fin n ↦ (w i).1) ≠ (C n).reconstruct (fun i : Fin n ↦ (w i).2) then
              (iidProdLaw n p w).toReal
            else 0)
          atTop (nhds 0) := by
  unfold IsPaperIndirectBlockErrorAchievable; rfl

/-- **Definition 2 (direct counterpart, average)**: `(R, D)` is directly achievable under the
average distortion criterion for `(q, {d^n})`. -/
def IsPaperDirectAvgAchievable {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  IsDirectAvgAchievable q dSeq R D

theorem isPaperDirectAvgAchievable_def {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsPaperDirectAvgAchievable q dSeq R D ↔ IsDirectAvgAchievable q dSeq R D := by
  unfold IsPaperDirectAvgAchievable; rfl

/-- **Definition 2 (direct counterpart, excess)**: `(R, D)` is directly excess-distortion
achievable for `(q, {d^n})`. -/
def IsPaperDirectExcessAchievable {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  IsDirectExcessAchievable q dSeq R D

theorem isPaperDirectExcessAchievable_def {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsPaperDirectExcessAchievable q dSeq R D ↔ IsDirectExcessAchievable q dSeq R D := by
  unfold IsPaperDirectExcessAchievable; rfl

/-! ### Definitions 3 & 4: Indirect and Direct `$f$-Separable Rate-Distortion Functions` -/

/-- **Definition 3(1)** (`\label{def:iRDF}`, Eq. (4)): `$f$-separable indirect rate-distortion
function` under the average distortion criterion, `ℐ_{f, d}(D)`. -/
noncomputable def fSepIndirectRDF {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (f : ℝ → ℝ) (d : X → Y → ℝ) (D : ℝ) : EReal :=
  opIndirectRDF p (fSepDist f d) D

theorem fSepIndirectRDF_def {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (f : ℝ → ℝ) (d : X → Y → ℝ) (D : ℝ) :
    fSepIndirectRDF p f d D = opIndirectRDF p (fSepDist f d) D := by
  unfold fSepIndirectRDF; rfl

/-- **Definition 3(2)**: `$f$-separable indirect rate-distortion function`
under the excess-distortion criterion, `\hat{ℐ}_{f, d}(D)`. -/
noncomputable def fSepIndirectExcessRDF {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (f : ℝ → ℝ) (d : X → Y → ℝ) (D : ℝ) : EReal :=
  opIndirectExcessRDF p (fSepDist f d) D

theorem fSepIndirectExcessRDF_def {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (f : ℝ → ℝ) (d : X → Y → ℝ) (D : ℝ) :
    fSepIndirectExcessRDF p f d D = opIndirectExcessRDF p (fSepDist f d) D := by
  unfold fSepIndirectExcessRDF; rfl

/-- **Definition 3 (`f = id`)**: classical separable indirect rate-distortion function `ℐ_d(D)`. -/
noncomputable def sepIndirectRDF {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (d : X → Y → ℝ) (D : ℝ) : EReal :=
  opIndirectRDF p (fun n ↦ separableBlockDistortion n d) D

theorem sepIndirectRDF_def {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (d : X → Y → ℝ) (D : ℝ) :
    sepIndirectRDF p d D = opIndirectRDF p (fun n ↦ separableBlockDistortion n d) D := by
  unfold sepIndirectRDF; rfl

/-- **Definition 3 (`f = id`, excess)**: classical separable indirect excess-distortion RDF
`\hat{ℐ}_d(D)`. -/
noncomputable def sepIndirectExcessRDF {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (d : X → Y → ℝ) (D : ℝ) : EReal :=
  opIndirectExcessRDF p (fun n ↦ separableBlockDistortion n d) D

theorem sepIndirectExcessRDF_def {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (d : X → Y → ℝ) (D : ℝ) :
    sepIndirectExcessRDF p d D =
      opIndirectExcessRDF p (fun n ↦ separableBlockDistortion n d) D := by
  unfold sepIndirectExcessRDF; rfl

/-- **Definition 4(1)** (`\label{def:dRDF}`, Eq. (5)): `$f$-separable direct rate-distortion
function` under the average distortion criterion, `ℛ_{f, d}(D)`. -/
noncomputable def fSepDirectRDF {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (f : ℝ → ℝ) (d : Z → Y → ℝ) (D : ℝ) : EReal :=
  opDirectRDF q (fSepDist f d) D

theorem fSepDirectRDF_def {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (f : ℝ → ℝ) (d : Z → Y → ℝ) (D : ℝ) :
    fSepDirectRDF q f d D = opDirectRDF q (fSepDist f d) D := by
  unfold fSepDirectRDF; rfl

/-- **Definition 4(2)**: `$f$-separable direct rate-distortion function`
under the excess-distortion criterion, `\hat{ℛ}_{f, d}(D)`. -/
noncomputable def fSepDirectExcessRDF {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (f : ℝ → ℝ) (d : Z → Y → ℝ) (D : ℝ) : EReal :=
  opDirectExcessRDF q (fSepDist f d) D

theorem fSepDirectExcessRDF_def {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (f : ℝ → ℝ) (d : Z → Y → ℝ) (D : ℝ) :
    fSepDirectExcessRDF q f d D = opDirectExcessRDF q (fSepDist f d) D := by
  unfold fSepDirectExcessRDF; rfl

/-- **Definition 4 (`f = id`)**: classical separable direct rate-distortion function `ℛ_d(D)`. -/
noncomputable def sepDirectRDF {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (d : Z → Y → ℝ) (D : ℝ) : EReal :=
  opDirectRDF q (fun n ↦ separableBlockDistortion n d) D

theorem sepDirectRDF_def {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (d : Z → Y → ℝ) (D : ℝ) :
    sepDirectRDF q d D = opDirectRDF q (fun n ↦ separableBlockDistortion n d) D := by
  unfold sepDirectRDF; rfl

/-- **Definition 4 (`f = id`, excess)**: classical separable direct excess-distortion RDF
`\hat{ℛ}_d(D)`. -/
noncomputable def sepDirectExcessRDF {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (d : Z → Y → ℝ) (D : ℝ) : EReal :=
  opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d) D

theorem sepDirectExcessRDF_def {Z Y : Type*} [Fintype Z] (q : PMF Z)
    (d : Z → Y → ℝ) (D : ℝ) :
    sepDirectExcessRDF q d D = opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d) D := by
  unfold sepDirectExcessRDF; rfl

/-- Specializing `f = id` in `fSepIndirectRDF` recovers `sepIndirectRDF` (Definition 3). -/
theorem fSepIndirectRDF_id_eq {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) (D : ℝ) :
    fSepIndirectRDF p id d D = sepIndirectRDF p d D := by
  simp only [fSepIndirectRDF, sepIndirectRDF]
  congr 1
  ext n x y
  exact fSepDist_id_eq_separableBlockDistortion hd n x y

/-- Specializing `f = id` in `fSepIndirectExcessRDF` recovers `sepIndirectExcessRDF`
(Definition 3). -/
theorem fSepIndirectExcessRDF_id_eq {X Z Y : Type*} [Fintype X] [Fintype Z] (p : PMF (X × Z))
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) (D : ℝ) :
    fSepIndirectExcessRDF p id d D = sepIndirectExcessRDF p d D := by
  simp only [fSepIndirectExcessRDF, sepIndirectExcessRDF]
  congr 1
  ext n x y
  exact fSepDist_id_eq_separableBlockDistortion hd n x y

/-- Specializing `f = id` in `fSepDirectRDF` recovers `sepDirectRDF` (Definition 4). -/
theorem fSepDirectRDF_id_eq {Z Y : Type*} [Fintype Z] (q : PMF Z)
    {d : Z → Y → ℝ} (hd : ∀ z y, 0 ≤ d z y) (D : ℝ) :
    fSepDirectRDF q id d D = sepDirectRDF q d D := by
  simp only [fSepDirectRDF, sepDirectRDF]
  congr 1
  ext n z y
  exact fSepDist_id_eq_separableBlockDistortion hd n z y

/-- Specializing `f = id` in `fSepDirectExcessRDF` recovers `sepDirectExcessRDF` (Definition 4). -/
theorem fSepDirectExcessRDF_id_eq {Z Y : Type*} [Fintype Z] (q : PMF Z)
    {d : Z → Y → ℝ} (hd : ∀ z y, 0 ≤ d z y) (D : ℝ) :
    fSepDirectExcessRDF q id d D = sepDirectExcessRDF q d D := by
  simp only [fSepDirectExcessRDF, sepDirectExcessRDF]
  congr 1
  ext n z y
  exact fSepDist_id_eq_separableBlockDistortion hd n z y

/-! ### Remark 2 & Eqs. (16)–(18): Amended Single-Letter Distortions -/

/-- Transformed single-letter distortion `\bar{d}(x, \hat{x}) := f(d(x, \hat{x}))` (Eq. (16)). -/
def barDist {X Y : Type*} (f : ℝ → ℝ) (d : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  f (d x y)

theorem barDist_def {X Y : Type*} (f : ℝ → ℝ) (d : X → Y → ℝ) (x : X) (y : Y) :
    barDist f d x y = f (d x y) := by
  unfold barDist; rfl

/-- Amended direct single-letter distortion `\tilde{d}(z, \hat{x}) := ∑_x p(x | z) f(d(x, \hat{x}))`
(Eq. (18)). -/
noncomputable def tildeDist {X Z Y : Type*} [Fintype X] (p : PMF (X × Z)) (f : ℝ → ℝ)
    (d : X → Y → ℝ) (z : Z) (y : Y) : ℝ :=
  indirectAmendedDist p (barDist f d) z y

theorem tildeDist_def {X Z Y : Type*} [Fintype X] (p : PMF (X × Z)) (f : ℝ → ℝ)
    (d : X → Y → ℝ) (z : Z) (y : Y) :
    tildeDist p f d z y = indirectAmendedDist p (barDist f d) z y := by
  unfold tildeDist; rfl

/-- Inverse-amended single-letter distortion `\hat{d}(z, \hat{x}) := f⁻¹(\tilde{d}(z, \hat{x}))`
(Eq. (17)) on the observation support `(p.map Prod.snd) z ≠ 0`, and `0` on null observations. -/
noncomputable def hatDist {X Z Y : Type*} [Fintype X] (p : PMF (X × Z)) (f : ℝ → ℝ)
    (d : X → Y → ℝ) (z : Z) (y : Y) : ℝ :=
  if (p.map Prod.snd) z = 0 then 0 else fInvOnNonneg f (tildeDist p f d z y)

theorem hatDist_def {X Z Y : Type*} [Fintype X] (p : PMF (X × Z)) (f : ℝ → ℝ)
    (d : X → Y → ℝ) (z : Z) (y : Y) :
    hatDist p f d z y =
      if (p.map Prod.snd) z = 0 then 0 else fInvOnNonneg f (tildeDist p f d z y) := by
  unfold hatDist; rfl

private lemma tildeDist_bounds_of_ne_zero {X Z Y : Type*} [Fintype X] [Nonempty X]
    (p : PMF (X × Z)) {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {z : Z} (hz : (p.map Prod.snd) z ≠ 0) (y : Y) :
    f 0 ≤ tildeDist p f d z y ∧ ∃ M : ℝ, 0 ≤ M ∧ tildeDist p f d z y ≤ f M := by
  classical
  have hz_pos : 0 < ((p.map Prod.snd) z).toReal :=
    ENNReal.toReal_pos hz (PMF.apply_ne_top _ z)
  have hsum1 : ∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hz_pos.ne']
    rw [PMF.map_apply,
      tsum_eq_sum (s := Finset.univ.image fun x : X ↦ (x, z)) fun w hw ↦ ?_,
      Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
    · simp [ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top p (x, z)]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hw
      have hne : z ≠ w.2 := fun h ↦ hw w.1 (Prod.ext rfl h)
      simp [hne]
  have hratio_nn : ∀ x : X, 0 ≤ (p (x, z)).toReal / ((p.map Prod.snd) z).toReal := fun _ ↦
    div_nonneg ENNReal.toReal_nonneg hz_pos.le
  let x₀ : X := Classical.arbitrary X
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ d x y
  have hM_ge : ∀ x : X, d x y ≤ M := fun x ↦
    Finset.le_sup' (fun x' : X ↦ d x' y) (Finset.mem_univ x)
  have hM0 : 0 ≤ M := (hd x₀ y).trans (hM_ge x₀)
  have hlow : f 0 ≤ tildeDist p f d z y := by
    rw [tildeDist_def, indirectAmendedDist_def]
    calc f 0
        = (∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f 0 := by
            rw [hsum1, one_mul]
      _ = ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f 0 :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * barDist f d x y :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hf_mono.monotoneOn le_rfl (hd x y) (hd x y)) (hratio_nn x)
  have hhigh : tildeDist p f d z y ≤ f M := by
    rw [tildeDist_def, indirectAmendedDist_def]
    calc ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * barDist f d x y
        ≤ ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f M :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hf_mono.monotoneOn (hd x y) hM0 (hM_ge x)) (hratio_nn x)
      _ = (∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f M :=
            (Finset.sum_mul _ _ _).symm
      _ = f M := by rw [hsum1, one_mul]
  exact ⟨hlow, M, hM0, hhigh⟩

/-- Non-negativity of `\hat{d}(z, \hat{x})` everywhere on `Z × Y`. -/
theorem hatDist_nonneg {X Z Y : Type*} [Fintype X] [Nonempty X] (p : PMF (X × Z))
    {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (z : Z) (y : Y) :
    0 ≤ hatDist p f d z y := by
  rw [hatDist_def]
  split_ifs with hz
  · exact le_rfl
  · obtain ⟨h0, hM⟩ := tildeDist_bounds_of_ne_zero p hf_mono hd hz y
    exact fInvOnNonneg_nonneg hf_mono h0 hM

/-- Fundamental compatibility identity between `barDist`, `hatDist`, and `tildeDist` on every
observation `z` with `(p.map Prod.snd) z ≠ 0`:
`\bar{d}_z(z, \hat{x}) := f(\hat{d}(z, \hat{x})) = \tilde{d}(z, \hat{x})`. -/
theorem barDist_hatDist_eq_tildeDist {X Z Y : Type*} [Fintype X] [Nonempty X]
    (p : PMF (X × Z)) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {z : Z} (hz : (p.map Prod.snd) z ≠ 0) (y : Y) :
    barDist f (hatDist p f d) z y = tildeDist p f d z y := by
  simp only [barDist_def, hatDist_def, hz, ↓reduceIte]
  obtain ⟨h0, hM⟩ := tildeDist_bounds_of_ne_zero p hf_mono hd hz y
  exact f_fInvOnNonneg_eq hf_cont hf_mono h0 hM

/-- Uniform upper bound on `tildeDist p f d z y` when `0 ≤ d x y ≤ Δ` (`0 ≤ Δ`). -/
theorem tildeDist_le_const {X Z Y : Type*} [Fintype X] (p : PMF (X × Z)) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdΔ : ∀ x y, d x y ≤ Δ) (z : Z) (y : Y) :
    tildeDist p f d z y ≤ max 0 (f Δ) := by
  rw [tildeDist_def]
  exact indirectAmendedDist_le_const p (le_max_left 0 (f Δ))
    (fun x y ↦ (hf_mono.monotoneOn (hd x y) hΔ (hdΔ x y)).trans (le_max_right 0 (f Δ))) z y

/-- Non-vacuity witness on `Fin 2` uniform diagonal source, Hamming distortion, and `f ξ = ξ ^ 2`:
`fSepDist (fun ξ ↦ ξ ^ 2) d 1` evaluates to `1` on mismatched symbols. -/
example :
    let d : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 0 else 1
    let f : ℝ → ℝ := fun ξ ↦ ξ ^ 2
    fSepDist f d 1 (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)) = 1 := by
  intro d f
  have hf_cont : ContinuousOn f (Ici 0) := (continuous_pow 2).continuousOn
  have hf_mono : StrictMonoOn f (Ici 0) := fun x hx y _ hxy ↦
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy.le)])
  have hd : ∀ a b, 0 ≤ d a b := fun a b ↦ by dsimp [d]; split_ifs <;> norm_num
  have hnn : 0 ≤ fSepDist f d 1 (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)) :=
    fSepDist_nonneg hf_mono hd 1 _ _
  have hfeq := f_fSepDist_eq hf_cont hf_mono hd le_rfl (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))
  have hval : f (fSepDist f d 1 (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))) = f 1 := by
    rw [hfeq]
    simp [f, d]
  exact hf_mono.injOn hnn (by norm_num) hval

end

end Papers.arxiv_2305_10549
