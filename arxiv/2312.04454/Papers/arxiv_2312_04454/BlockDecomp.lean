module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.Defs
public import PaperLib.Analysis.Fourier.BoundedComplexity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Periodic Block Decomposition (Lemma 1)

Unit-period exponential character `eUnit`, Sahasrabudhe's even period `structurePeriod`, aligned
block extraction `exists_periodic_block_subseq`, and Lemma 1 (`structurelem`) from Section 4
of Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`),
proved under standard Lean axioms and `Fourier.sahasrabudhe_boundedComplexity`.

## Main declarations

- `eUnit`: unit-period complex exponential `e(x) = exp(2π i x)` and basic arithmetic/Lipschitz API.
- `structurePeriod`: canonical even period `D(R, d) ≥ 2` doubled from Sahasrabudhe's theorem.
- `exists_periodic_block_subseq`: `D`-aligned periodic block decomposition with convergent endpoint
  ratios along an infinite subsequence.
- `structurelem`: Lemma 1 (`main.tex:170-177`) decomposing `Q_N` into `l ≤ D` periodic blocks plus
  an `o(N)`-sparse bounded-coefficient error polynomial.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

private lemma tendsto_floor_ceil_div {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto (fun N : ℕ ↦ ((⌊α * (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds α) ∧
    Filter.Tendsto (fun N : ℕ ↦ (⌈α * (N : ℝ)⌉₊ : ℝ) / (N : ℝ)) Filter.atTop (nhds α) := by
  have hup : Filter.Tendsto (fun N : ℕ ↦ α + (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds (α + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hup
  constructor <;> exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [le_div_iff₀ hNpos]; first | (push_cast; exact (Nat.lt_floor_add_one _).le) |
        exact Nat.le_ceil _⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
      first | (push_cast; linarith [Nat.floor_le (mul_nonneg hα hNpos.le)]) |
        exact (Nat.ceil_lt_add_one (mul_nonneg hα hNpos.le)).le⟩)

public section

/-- Principal filter `atTop ⊓ principal S` is nontrivial whenever `S ⊆ ℕ` is infinite. -/
theorem neBot_inf_princ {S : Set ℕ} (hS : S.Infinite) :
    (Filter.atTop ⊓ Filter.principal S).NeBot := by
  rw [Filter.inf_principal_neBot_iff]; intro U hU
  rcases Filter.mem_atTop_sets.mp hU with ⟨N₀, hN₀⟩
  exact ⟨Nat.nth (· ∈ S) N₀, hN₀ _ ((Nat.nth_strictMono hS).id_le N₀),
    Nat.nth_mem_of_infinite hS N₀⟩

/-- Pigeonhole over a finite set `F` along an infinite subset `S ⊆ ℕ`. -/
theorem exists_infinite_subset_const {α : Type*} {F : Finset α}
    {S : Set ℕ} (hS : S.Infinite) {f : ℕ → α} (hf : ∀ N ∈ S, f N ∈ F) :
    ∃ a ∈ F, ∃ S' ⊆ S, S'.Infinite ∧ ∀ N ∈ S', f N = a := by
  by_contra! h
  have hfin : ∀ a ∈ F, (S ∩ f ⁻¹' {a}).Finite := fun a ha ↦ by
    by_contra hinf; rcases h a ha _ Set.inter_subset_left hinf with ⟨N, hN, hne⟩; exact hne hN.2
  exact hS ((F.finite_toSet.biUnion hfin).subset fun N hN ↦ Set.mem_biUnion (hf N hN) ⟨hN, rfl⟩)

/-- Sequential compactness along an infinite subset `S ⊆ ℕ` into a compact first-countable set. -/
theorem exists_infinite_subset_tendsto {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsCompact K) {S : Set ℕ} (hS : S.Infinite)
    {x : ℕ → X} (hx : ∀ N ∈ S, x N ∈ K) :
    ∃ S' ⊆ S, S'.Infinite ∧ ∃ a ∈ K,
      Filter.Tendsto x (Filter.atTop ⊓ Filter.principal S') (nhds a) := by
  let φ := Nat.nth (· ∈ S); have hφ := Nat.nth_strictMono hS
  rcases hK.tendsto_subseq (fun k ↦ hx (φ k) (Nat.nth_mem_of_infinite hS k)) with
    ⟨a, haK, ψ, hψ, hlim⟩
  let η := φ ∘ ψ; have hη := hφ.comp hψ
  refine ⟨Set.range η, by rintro _ ⟨k, rfl⟩; exact Nat.nth_mem_of_infinite hS _,
    Set.infinite_range_of_injective hη.injective, a, haK, ?_⟩
  rw [Filter.tendsto_iff_forall_eventually_mem]; intro U hU
  rcases Filter.eventually_atTop.mp (hlim hU) with ⟨k₀, hk₀⟩
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨η k₀, fun N hN ⟨k, hk⟩ ↦ ?_⟩
  have hle : η k₀ ≤ η k := by rw [hk]; exact hN
  have hk_mem : x (η k) ∈ U := hk₀ k (hη.le_iff_le.mp hle)
  rwa [hk] at hk_mem

/-- Coefficient formula for `∑ k ∈ s, C (f k) * X ^ k`. -/
theorem coeff_sum_C_X_pow (s : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ s, C (f k) * X ^ k).coeff n = if n ∈ s then f n else 0 := by
  classical
  rw [finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · exact (Finset.sum_eq_single n (fun _ _ h ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h.symm)
      fun h ↦ absurd hn h).trans (by simp)
  · exact Finset.sum_eq_zero fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hk) hn

/-- Locate `x` inside one subinterval `[f i, f (i + 1))` of a partition `f : Fin (L + 1) → α`. -/
theorem exists_interval_idx {α : Type*} [LinearOrder α] {L : ℕ} {f : Fin (L + 1) → α}
    {x : α} (hf0 : f 0 ≤ x) (hfL : x < f ⟨L, Nat.lt_succ_self L⟩) :
    ∃ i : Fin L, f i.castSucc ≤ x ∧ x < f i.succ := by
  classical
  let leSet := Finset.univ.filter fun r : Fin (L + 1) ↦ f r ≤ x
  let rmax := leSet.max' ⟨0, by simp [leSet, hf0]⟩
  have hle : f rmax ≤ x := (Finset.mem_filter.mp (leSet.max'_mem _)).2
  have hlt : rmax.val < L := by
    by_contra hge; have := rmax.isLt
    exact not_lt_of_ge ((Fin.ext (by dsimp; omega) :
      rmax = ⟨L, Nat.lt_succ_self L⟩) ▸ hle) hfL
  refine ⟨⟨rmax.val, hlt⟩, hle, ?_⟩; by_contra hge; push Not at hge
  have hmax : (⟨rmax.val, hlt⟩ : Fin L).succ ≤ rmax :=
    Finset.le_max' leSet _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  simp only [Fin.le_def, Fin.val_succ] at hmax; omega

/-- Equivalence `n ∈ Ioo ⌊a⌋₊ ⌈b⌉₊ ↔ a < n < b` for `0 ≤ a`. -/
private lemma mem_Ioo_floor_ceil_iff {a b : ℝ} (ha : 0 ≤ a) {n : ℕ} :
    n ∈ Finset.Ioo ⌊a⌋₊ ⌈b⌉₊ ↔ a < (n : ℝ) ∧ (n : ℝ) < b := by
  rw [Finset.mem_Ioo, Nat.floor_lt ha, Nat.lt_ceil]

/-- Disjointness of `Finset.Ioo ⌊ρ j * N⌋₊ ⌈ρ (j + 1) * N⌉₊` across distinct indices `j`. -/
theorem disjoint_Ioo_floor_ceil {l : ℕ} {ρ : Fin (l + 1) → ℝ} (hρ : StrictMono ρ)
    (hρ0 : 0 ≤ ρ 0) (N : ℕ) {j₁ j₂ : Fin l} (hne : j₁ ≠ j₂) :
    Disjoint (Finset.Ioo ⌊ρ j₁.castSucc * (N : ℝ)⌋₊ ⌈ρ j₁.succ * (N : ℝ)⌉₊)
      (Finset.Ioo ⌊ρ j₂.castSucc * (N : ℝ)⌋₊ ⌈ρ j₂.succ * (N : ℝ)⌉₊) := by
  have hnn : ∀ r, 0 ≤ ρ r := fun r ↦ hρ0.trans (hρ.monotone (Fin.zero_le r))
  rw [Finset.disjoint_left]; intro n hn₁ hn₂
  rw [mem_Ioo_floor_ceil_iff (mul_nonneg (hnn _) (Nat.cast_nonneg N))] at hn₁ hn₂
  rcases lt_or_gt_of_ne hne with h | h
  · have := mul_le_mul_of_nonneg_right (hρ.monotone (show j₁.succ ≤ j₂.castSucc by
      simp only [Fin.lt_def, Fin.le_def] at h ⊢; exact h)) (Nat.cast_nonneg N); linarith
  · have := mul_le_mul_of_nonneg_right (hρ.monotone (show j₂.succ ≤ j₁.castSucc by
      simp only [Fin.lt_def, Fin.le_def] at h ⊢; exact h)) (Nat.cast_nonneg N); linarith

/-- Unit-period complex exponential character `e(x) = exp(2π i x)`. -/
noncomputable def eUnit (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I)

theorem eUnit_def :
    eUnit = fun x : ℝ ↦ Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I) := by rfl

@[simp] theorem eUnit_apply (x : ℝ) :
    eUnit x = Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I) := by rfl

theorem eUnit_zero : eUnit 0 = 1 := by simp

theorem norm_eUnit (x : ℝ) : ‖eUnit x‖ = 1 := by
  rw [eUnit_apply, show 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I =
    Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

theorem eUnit_add (x y : ℝ) : eUnit (x + y) = eUnit x * eUnit y := by
  rw [eUnit_apply, eUnit_apply, eUnit_apply, ← Complex.exp_add]; congr 1; push_cast; ring

theorem eUnit_sub (x y : ℝ) : eUnit (x - y) = eUnit x / eUnit y := by
  rw [eUnit_apply, eUnit_apply, eUnit_apply, ← Complex.exp_sub]; congr 1; push_cast; ring

theorem eUnit_neg (x : ℝ) : eUnit (-x) = starRingEnd ℂ (eUnit x) := by
  rw [eUnit_apply, eUnit_apply, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]; ring

theorem eUnit_int (k : ℤ) : eUnit (k : ℝ) = 1 := by
  rw [eUnit_apply, show 2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * Complex.I =
    (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem norm_eUnit_sub_le (α β : ℝ) : ‖eUnit α - eUnit β‖ ≤ 2 * Real.pi * |α - β| := by
  have hsplit : eUnit α - eUnit β =
      eUnit ((α + β) / 2) * (eUnit ((α - β) / 2) - eUnit (-((α - β) / 2))) := by
    rw [mul_sub, ← eUnit_add, ← eUnit_add]; congr 1 <;> ring_nf
  have h1 : eUnit ((α - β) / 2) =
      (Real.cos (Real.pi * (α - β)) : ℂ) + (Real.sin (Real.pi * (α - β)) : ℂ) * Complex.I := by
    rw [eUnit_apply, show 2 * (Real.pi : ℂ) * (((α - β) / 2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi * (α - β) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I _
  have h2 : eUnit (-((α - β) / 2)) =
      (Real.cos (Real.pi * (α - β)) : ℂ) - (Real.sin (Real.pi * (α - β)) : ℂ) * Complex.I := by
    rw [eUnit_neg, h1]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hsplit, norm_mul, norm_eUnit, one_mul, h1, h2,
    show ((Real.cos (Real.pi * (α - β)) : ℂ) + (Real.sin (Real.pi * (α - β)) : ℂ) * Complex.I) -
      ((Real.cos (Real.pi * (α - β)) : ℂ) - (Real.sin (Real.pi * (α - β)) : ℂ) * Complex.I) =
      2 * (Real.sin (Real.pi * (α - β)) : ℂ) * Complex.I by ring]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one]
  have := Real.abs_sin_le_abs (x := Real.pi * (α - β))
  rw [abs_mul, abs_of_pos Real.pi_pos] at this; linarith

/-- Canonical even period `D(R, d) ≥ 2` associated to `(R, d)`, obtained by doubling
Sahasrabudhe's bounded-complexity period so `D`-aligned partitions have `< D` blocks. -/
noncomputable def structurePeriod (R : Finset ℤ) (d : ℕ) : ℕ :=
  2 * (Fourier.sahasrabudhe_boundedComplexity_re_poly R d).choose

theorem structurePeriod_def (R : Finset ℤ) (d : ℕ) :
    structurePeriod R d =
      2 * (Fourier.sahasrabudhe_boundedComplexity_re_poly R d).choose := by rfl

theorem two_le_structurePeriod (R : Finset ℤ) (d : ℕ) : 2 ≤ structurePeriod R d := by
  rw [structurePeriod_def]
  have := (Fourier.sahasrabudhe_boundedComplexity_re_poly R d).choose_spec.choose; omega

theorem even_structurePeriod (R : Finset ℤ) (d : ℕ) : Even (structurePeriod R d) := by
  rw [structurePeriod_def]; exact even_two_mul _

private lemma aligned_partition_of_sahasrabudhe {R : Finset ℤ} {D₀ N : ℕ} (hD₀ : 2 ≤ D₀)
    (hDN : 2 * D₀ ≤ N) {q : ℕ → ℤ} (hq : ∀ n ≤ N, q n ∈ R)
    {L₀ : ℕ} (hL₀1 : 1 ≤ L₀) (hL₀D : L₀ < D₀) {s₀ : Fin (L₀ + 1) → ℕ}
    (hs₀_mono : StrictMono s₀) (hs₀0 : s₀ 0 = 0) (hs₀L : s₀ ⟨L₀, Nat.lt_succ_self L₀⟩ = N + 1)
    {ε₀ : Fin L₀ → Fin D₀ → ℤ}
    (hε₀ : ∀ j n, s₀ j.castSucc ≤ n → n < s₀ j.succ →
      q n = ε₀ j ⟨n % D₀, Nat.mod_lt n (by omega)⟩) :
    let D := 2 * D₀
    ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
      ∃ s : Fin (L + 1) → ℕ, StrictMono s ∧ s 0 = 0 ∧ s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
        (∀ i : Fin L, D ∣ s i.castSucc) ∧ (∀ i : Fin L, s i.succ < N + 1 → D ∣ s i.succ) ∧
        ∃ ε : Fin L → Fin D → ℤ, (∀ i m, ε i m ∈ R) ∧
          (∀ i : Fin L, ∀ m : Fin D, ∃ n ≤ N, n % D = m.val ∧ q n = ε i m) ∧
          ∀ i : Fin L, ∀ n, s i.castSucc ≤ n → n < s i.succ →
            q n = ε i ⟨n % D, Nat.mod_lt n (by omega)⟩ := by
  classical
  intro D; have hDpos : 0 < D := by omega
  let interior : Finset (Fin (L₀ + 1)) :=
    (Finset.univ.erase (0 : Fin (L₀ + 1))).erase ⟨L₀, Nat.lt_succ_self L₀⟩
  let B : Finset ℕ := ({0, N + 1} : Finset ℕ) ∪ interior.image (fun j ↦ (s₀ j / D) * D) ∪
    interior.image (fun j ↦ min ((s₀ j / D + 1) * D) (N + 1))
  have h0B : 0 ∈ B := by simp [B]
  have hNB : N + 1 ∈ B := by simp [B]
  have hBle : ∀ x ∈ B, x ≤ N + 1 := fun x hx ↦ by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hx
    rcases hx with ((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, _, rfl⟩
    · omega
    · omega
    · have hjlt : s₀ j < N + 1 := hs₀L ▸ hs₀_mono (by
        have hne := (Finset.mem_erase.mp hj).1; have := j.isLt
        change j.val < L₀; by_contra hge; exact hne (Fin.ext (by dsimp; omega)))
      exact (Nat.div_mul_le_self _ _).trans hjlt.le
    · exact min_le_right _ _
  have hBdvd : ∀ x ∈ B, x < N + 1 → D ∣ x := fun x hx hlt ↦ by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hx
    rcases hx with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · exact dvd_zero D
    · omega
    · exact dvd_mul_left D _
    · rw [min_eq_left_of_lt (by by_contra h; push Not at h; rw [min_eq_right h] at hlt; omega)]
      exact dvd_mul_left D _
  have hBcard_ge : 2 ≤ B.card :=
    (Finset.card_pair (by omega) : ({0, N + 1} : Finset ℕ).card = 2) ▸
      Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
  have hBcard_le : B.card ≤ 2 * L₀ := by
    have hne : (⟨L₀, Nat.lt_succ_self L₀⟩ : Fin (L₀ + 1)) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hint : interior.card = L₀ - 1 := by
      dsimp [interior]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have h1 := Finset.card_union_le
      (({0, N + 1} : Finset ℕ) ∪ interior.image (fun j ↦ (s₀ j / D) * D))
      (interior.image (fun j ↦ min ((s₀ j / D + 1) * D) (N + 1)))
    have h2 := Finset.card_union_le ({0, N + 1} : Finset ℕ)
      (interior.image (fun j ↦ (s₀ j / D) * D))
    have h3 : ({0, N + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    have h4 := Finset.card_image_le (f := fun j ↦ (s₀ j / D) * D) (s := interior)
    have h5 := Finset.card_image_le (f := fun j ↦ min ((s₀ j / D + 1) * D) (N + 1)) (s := interior)
    change B.card ≤ _ at h1; omega
  let L := B.card - 1; have hBcard : B.card = L + 1 := by omega
  let s : Fin (L + 1) → ℕ := fun i ↦ B.orderEmbOfFin hBcard i
  have hs_mono : StrictMono s := (B.orderEmbOfFin hBcard).strictMono
  have hs0 : s 0 = 0 := by
    change B.orderEmbOfFin hBcard ⟨0, Nat.succ_pos L⟩ = 0
    rw [Finset.orderEmbOfFin_zero hBcard (Nat.succ_pos L)]
    exact le_antisymm (Finset.min'_le B 0 h0B) (Nat.zero_le _)
  have hsL : s ⟨L, Nat.lt_succ_self L⟩ = N + 1 := by
    change B.orderEmbOfFin hBcard ⟨L + 1 - 1, Nat.sub_lt (Nat.succ_pos L) Nat.zero_lt_one⟩ = N + 1
    rw [Finset.orderEmbOfFin_last hBcard (Nat.succ_pos L)]
    exact le_antisymm (Finset.max'_le B _ _ hBle) (Finset.le_max' B (N + 1) hNB)
  have hs_dvdL : ∀ i : Fin L, D ∣ s i.castSucc := fun i ↦
    hBdvd _ (B.orderEmbOfFin_mem hBcard i.castSucc) (hsL ▸ hs_mono (by simp [Fin.lt_def]))
  have hs_dvdR : ∀ i : Fin L, s i.succ < N + 1 → D ∣ s i.succ := fun i hlt ↦
    hBdvd _ (B.orderEmbOfFin_mem hBcard i.succ) hlt
  have hno_between : ∀ (i : Fin L) (x : ℕ), x ∈ B → ¬(s i.castSucc < x ∧ x < s i.succ) := by
    intro i x hx ⟨h1, h2⟩
    rcases (Finset.range_orderEmbOfFin B hBcard ▸ hx : x ∈ Set.range (B.orderEmbOfFin hBcard))
      with ⟨r, rfl⟩
    have r1 := hs_mono.lt_iff_lt.mp h1; have r2 := hs_mono.lt_iff_lt.mp h2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at r1 r2; omega
  have hex_pat : ∀ i : Fin L, ∃ p : Fin D → ℤ, (∀ m, p m ∈ R) ∧
      (∀ m : Fin D, ∃ n ≤ N, n % D = m.val ∧ q n = p m) ∧
      ∀ n, s i.castSucc ≤ n → n < s i.succ → q n = p ⟨n % D, Nat.mod_lt n hDpos⟩ := fun i ↦ by
    set a := s i.castSucc; set b := s i.succ
    have hab : a < b := hs_mono (by simp [Fin.lt_def])
    have hbN : b ≤ N + 1 := hsL ▸ hs_mono.monotone (by simp [Fin.le_def])
    rcases hs_dvdL i with ⟨ka, hka⟩
    have hmod_add : ∀ m : Fin D, (a + m.val) % D = m.val := fun m ↦ by
      dsimp only [a]; rw [hka, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
    by_cases hshort : b - a ≤ D
    · refine ⟨fun m ↦ if a + m.val < b then q (a + m.val) else q m.val,
        fun m ↦ by dsimp only; split_ifs <;> exact hq _ (by omega),
        fun m ↦ if hm : a + m.val < b then ⟨a + m.val, by omega, hmod_add m, by simp [hm]⟩
          else ⟨m.val, by omega, Nat.mod_eq_of_lt m.isLt, by simp [hm]⟩, fun n hna hnb ↦ ?_⟩
      have hrem : a + n % D = n := by
        have hk : n / D = ka := Nat.div_eq_of_lt_le (by rw [mul_comm, ← hka]; exact hna)
          (by have : a + D = (ka + 1) * D := by dsimp only [a]; rw [hka]; ring
              omega)
        have hdiv := Nat.div_add_mod n D; rwa [hk, ← hka] at hdiv
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hrem.symm ▸ hnb) h, hrem]
    · push Not at hshort
      have hno_s0 : ∀ r : Fin (L₀ + 1), ¬(a < s₀ r ∧ s₀ r < b) := fun r ⟨hr1, hr2⟩ ↦ by
        have hr_int : r ∈ interior := Finset.mem_erase.mpr
          ⟨fun h ↦ by rw [h, hs₀L] at hr2; omega,
           Finset.mem_erase.mpr ⟨fun h ↦ by rw [h, hs₀0] at hr1; omega, Finset.mem_univ _⟩⟩
        let u := (s₀ r / D) * D; let v := min ((s₀ r / D + 1) * D) (N + 1)
        have huB : u ∈ B := Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr_int))
        have hvB : v ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr_int)
        have hs_lt_v : s₀ r < v := lt_min (by
          have := Nat.div_add_mod (s₀ r) D; have := Nat.mod_lt (s₀ r) hDpos; nlinarith)
          (lt_of_lt_of_le hr2 hbN)
        have h1 : u ≤ s₀ r := Nat.div_mul_le_self _ _
        have h2 : v ≤ u + D := (min_le_left _ _).trans_eq (by dsimp [u]; ring)
        have hua : u ≤ a := by by_contra h; exact hno_between i u huB ⟨by omega, by omega⟩
        have hbv : b ≤ v := by by_contra h; exact hno_between i v hvB ⟨by omega, by omega⟩
        omega
      rcases exists_interval_idx (hs₀0 ▸ Nat.zero_le a) (hs₀L.symm ▸ lt_of_lt_of_le hab hbN) with
        ⟨j, hj1, hj2⟩
      have hb_le : b ≤ s₀ j.succ := by by_contra h; exact hno_s0 j.succ ⟨hj2, by omega⟩
      let p : Fin D → ℤ := fun m ↦ ε₀ j ⟨m.val % D₀, Nat.mod_lt _ (by omega)⟩
      have hp_eq : ∀ n, a ≤ n → n < b → q n = p ⟨n % D, Nat.mod_lt n hDpos⟩ := fun n h1 h2 ↦ by
        rw [hε₀ j n (hj1.trans h1) (h2.trans_le hb_le)]
        exact congrArg (ε₀ j) (Fin.ext (Nat.mod_mod_of_dvd n ⟨2, by ring⟩).symm)
      refine ⟨p, fun m ↦ ?_, fun m ↦ ?_, hp_eq⟩
      · have hm_lt : a + m.val < b := by have := m.isLt; omega
        have hrep := hp_eq (a + m.val) (by omega) hm_lt
        rw [show p ⟨(a + m.val) % D, Nat.mod_lt _ hDpos⟩ = p m from
          congrArg p (Fin.ext (hmod_add m))] at hrep
        exact hrep ▸ hq _ (by omega)
      · have hm_lt : a + m.val < b := by have := m.isLt; omega
        refine ⟨a + m.val, by omega, hmod_add m, ?_⟩
        rw [hp_eq (a + m.val) (by omega) hm_lt]; exact congrArg p (Fin.ext (hmod_add m))
  exact ⟨L, by omega, by omega, s, hs_mono, hs0, hsL, hs_dvdL, hs_dvdR,
    fun i ↦ (hex_pat i).choose, fun i m ↦ (hex_pat i).choose_spec.1 m,
    fun i m ↦ (hex_pat i).choose_spec.2.1 m, fun i n h1 h2 ↦ (hex_pat i).choose_spec.2.2 n h1 h2⟩

/-- Intermediate `D`-aligned periodic block decomposition along an infinite subsequence with
convergent normalized interval endpoints at `D = structurePeriod R d`. -/
theorem exists_periodic_block_subseq (R : Finset ℤ) (d : ℕ) :
    ∃ D : ℕ, ∃ hD : 2 ≤ D, D = structurePeriod R d ∧ Even D ∧
      ∀ (S : Set ℕ), S.Infinite → ∀ (Q : ℕ → ℂ[X]),
        (∀ N ∈ S, (Q N).natDegree = N ∧
          (∀ n ≤ N, ∃ c ∈ R, (Q N).coeff n = (c : ℂ)) ∧
          trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d) →
        ∃ S' ⊆ S, S'.Infinite ∧ ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ εBlock : Fin L → Fin D → ℤ, (∀ i m, εBlock i m ∈ R) ∧
          ∃ s : ℕ → Fin (L + 1) → ℕ, ∃ σ : Fin (L + 1) → ℝ,
            σ 0 = 0 ∧ σ ⟨L, Nat.lt_succ_self L⟩ = 1 ∧ Monotone σ ∧
            (∀ j : Fin (L + 1), Filter.Tendsto (fun N : ℕ ↦ (s N j : ℝ) / (N : ℝ))
              (Filter.atTop ⊓ Filter.principal S') (nhds (σ j))) ∧
            ∀ N ∈ S', D ≤ N ∧ StrictMono (s N) ∧ s N 0 = 0 ∧
              s N ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧ (∀ i : Fin L, D ∣ s N i.castSucc) ∧
              (∀ i : Fin L, s N i.succ < N + 1 → D ∣ s N i.succ) ∧
              (∀ i : Fin L, ∀ m : Fin D,
                ∃ n ≤ N, n % D = m.val ∧ (Q N).coeff n = (εBlock i m : ℂ)) ∧
              ∀ i : Fin L, ∀ n, s N i.castSucc ≤ n → n < s N i.succ →
                (Q N).coeff n =
                  (εBlock i ⟨n % D, Nat.mod_lt n (lt_of_lt_of_le Nat.zero_lt_two hD)⟩ : ℂ) := by
  classical
  let D := structurePeriod R d; have hD : 2 ≤ D := two_le_structurePeriod R d
  have hDpos : 0 < D := lt_of_lt_of_le Nat.zero_lt_two hD
  refine ⟨D, hD, rfl, even_structurePeriod R d, fun S hS Q hQ ↦ ?_⟩
  let D₀ := (Fourier.sahasrabudhe_boundedComplexity_re_poly R d).choose
  have hD₀ := (Fourier.sahasrabudhe_boundedComplexity_re_poly R d).choose_spec.choose
  have hsah := (Fourier.sahasrabudhe_boundedComplexity_re_poly R d).choose_spec.choose_spec
  have hD_eq : D = 2 * D₀ := structurePeriod_def R d
  let S₁ := S ∩ Set.Ici D
  have hS₁_inf : S₁.Infinite := Set.Infinite.mono
    (fun N (h : N ∈ S \ (Finset.range D : Set ℕ)) ↦
      ⟨h.1, by change D ≤ N; have hnr : N ∉ (Finset.range D : Set ℕ) := h.2
               rw [Finset.mem_coe, Finset.mem_range] at hnr; omega⟩)
    (hS.sdiff (Finset.finite_toSet (Finset.range D)))
  have hexN : ∀ N ∈ S₁, ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
      ∃ s : Fin (L + 1) → ℕ, StrictMono s ∧ s 0 = 0 ∧ s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
        (∀ i : Fin L, D ∣ s i.castSucc) ∧ (∀ i : Fin L, s i.succ < N + 1 → D ∣ s i.succ) ∧
        ∃ ε : Fin L → Fin D → ℤ, (∀ i m, ε i m ∈ R) ∧
          (∀ i : Fin L, ∀ m : Fin D, ∃ n ≤ N, n % D = m.val ∧ (Q N).coeff n = (ε i m : ℂ)) ∧
          ∀ i : Fin L, ∀ n, s i.castSucc ≤ n → n < s i.succ →
            (Q N).coeff n = (ε i ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) := fun N ⟨hNS, hDN⟩ ↦ by
    rcases hQ N hNS with ⟨hdeg, hcoeff, hroots⟩
    rcases hcoeff 0 (Nat.zero_le N) with ⟨c₀, _, _⟩
    let q : ℕ → ℤ := fun n ↦ if hn : n ≤ N then (hcoeff n hn).choose else c₀
    have hqR : ∀ n ≤ N, q n ∈ R := fun n hn ↦ by
      simp only [q, hn, ↓reduceDIte]; exact (hcoeff n hn).choose_spec.1
    have hq_cast : ∀ n ≤ N, (Q N).coeff n = (q n : ℂ) := fun n hn ↦ by
      simp only [q, hn, ↓reduceDIte]; exact (hcoeff n hn).choose_spec.2
    have hroots' : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        (∑ n ∈ Finset.range (N + 1),
          (q n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I)).re = 0}.encard ≤ d := by
      rw [trigZeroCount_apply] at hroots
      have heval : ∀ θ : ℝ, (Q N).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
          ∑ n ∈ Finset.range (N + 1),
            (q n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I) := fun θ ↦ by
        rw [eval_eq_sum_range, hdeg]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_range] at hn; rw [hq_cast n (by omega), ← Complex.exp_nat_mul]
        congr 2; ring
      simpa only [heval] using hroots
    obtain ⟨L₀, hL₀1, hL₀D, s₀, hs₀_mono, hs₀0, hs₀L, ε₀, _, hε₀⟩ := hsah N q hqR hroots'
    obtain ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, hdvdL, hdvdR, ε, hεR, hreal, hpat⟩ :=
      aligned_partition_of_sahasrabudhe hD₀ (hD_eq ▸ hDN) hqR hL₀1 hL₀D hs₀_mono hs₀0 hs₀L hε₀
    refine ⟨L, hL1, hD_eq ▸ hLD, s, hs_mono, hs0, hsL, fun i ↦ hD_eq ▸ hdvdL i,
      fun i h ↦ hD_eq ▸ hdvdR i h, fun i m ↦ ε i (m.cast hD_eq),
      fun i m ↦ hεR i (m.cast hD_eq), fun i m ↦ ?_, fun i n h1 h2 ↦ ?_⟩
    · rcases hreal i (m.cast hD_eq) with ⟨n, hnN, hmod, hqn⟩
      refine ⟨n, hnN, ?_, by rw [hq_cast n hnN, hqn]⟩
      change n % (2 * D₀) = (m.cast hD_eq).val at hmod
      rw [Fin.val_cast, ← hD_eq] at hmod; exact hmod
    · have := hs_mono.monotone (show i.succ ≤ ⟨L, Nat.lt_succ_self L⟩ by simp [Fin.le_def])
      rw [hq_cast n (by omega), hpat i n h1 h2]; rfl
  let Lfun : ℕ → ℕ := fun N ↦ if h : N ∈ S₁ then (hexN N h).choose else 1
  rcases exists_infinite_subset_const hS₁_inf (f := Lfun) (F := Finset.Ico 1 D)
      (fun N hN ↦ by
        have hN1 : N ∈ S₁ := hN; simp only [Lfun, hN1, ↓reduceDIte]
        exact Finset.mem_Ico.mpr ⟨(hexN N hN1).choose_spec.1, (hexN N hN1).choose_spec.2.1⟩) with
    ⟨L, hL_Ico, S₂, hS₂_sub, hS₂_inf, hL_eq⟩
  rcases Finset.mem_Ico.mp hL_Ico with ⟨hL1, hLD⟩
  have hexS₂ : ∀ N ∈ S₂, ∃ s : Fin (L + 1) → ℕ, StrictMono s ∧ s 0 = 0 ∧
      s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧ (∀ i : Fin L, D ∣ s i.castSucc) ∧
      (∀ i : Fin L, s i.succ < N + 1 → D ∣ s i.succ) ∧ ∃ ε : Fin L → Fin D → ℤ,
        (∀ i m, ε i m ∈ R) ∧
        (∀ i : Fin L, ∀ m : Fin D, ∃ n ≤ N, n % D = m.val ∧ (Q N).coeff n = (ε i m : ℂ)) ∧
        ∀ i : Fin L, ∀ n, s i.castSucc ≤ n → n < s i.succ →
          (Q N).coeff n = (ε i ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) := fun N hN ↦ by
    have hN1 : N ∈ S₁ := hS₂_sub hN
    have hLN : (hexN N hN1).choose = L := by
      have h := hL_eq N hN; simp only [Lfun, hN1, ↓reduceDIte] at h; exact h
    exact hLN ▸ (hexN N hN1).choose_spec.2.2
  choose s_raw hs_mono hs0 hsL hdvdL hdvdR ε_raw hεR_raw hreal hpat using hexS₂
  let s : ℕ → Fin (L + 1) → ℕ := fun N ↦ if h : N ∈ S₂ then s_raw N h else fun j ↦ j.val
  let εfun : ℕ → Fin L → Fin D → ℤ := fun N ↦ if h : N ∈ S₂ then ε_raw N h else fun _ _ ↦ 0
  rcases exists_infinite_subset_const hS₂_inf (f := εfun)
      (F := Fintype.piFinset fun _ : Fin L ↦ Fintype.piFinset fun _ : Fin D ↦ R)
      (fun N hN ↦ by
        simp only [εfun, hN, ↓reduceDIte]
        exact Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun m ↦ hεR_raw N hN i m)
      with ⟨εBlock, hε_in, S₃, hS₃_sub, hS₃_inf, hε_eq⟩
  have hεR : ∀ i m, εBlock i m ∈ R := by simpa [Fintype.mem_piFinset] using hε_in
  have hratio_mem : ∀ N ∈ S₃, (fun j ↦ (s N j : ℝ) / (N : ℝ)) ∈
      Set.pi Set.univ fun _ : Fin (L + 1) ↦ Set.Icc (0 : ℝ) 2 := fun N hN j _ ↦ by
    have hN2 := hS₃_sub hN; have hDN : D ≤ N := (hS₂_sub hN2).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le hDpos hDN
    have hs_le : s N j ≤ N + 1 := by
      simp only [s, hN2, ↓reduceDIte]
      exact ((hs_mono N hN2).monotone (Nat.le_of_lt_succ j.isLt)).trans_eq (hsL N hN2)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_iff₀ hNpos).mpr ?_⟩
    have : (s N j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hs_le
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  rcases exists_infinite_subset_tendsto (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      hS₃_inf hratio_mem with ⟨S', hS'_sub, hS'_inf, σ, _, hσ_lim⟩
  have hNeBot : (Filter.atTop ⊓ Filter.principal S').NeBot := neBot_inf_princ hS'_inf
  have hσ_coord := tendsto_pi_nhds.mp hσ_lim
  have hs_all : ∀ N ∈ S', D ≤ N ∧ StrictMono (s N) ∧ s N 0 = 0 ∧
      s N ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧ (∀ i : Fin L, D ∣ s N i.castSucc) ∧
      (∀ i : Fin L, s N i.succ < N + 1 → D ∣ s N i.succ) ∧
      (∀ i : Fin L, ∀ m : Fin D, ∃ n ≤ N, n % D = m.val ∧ (Q N).coeff n = (εBlock i m : ℂ)) ∧
      ∀ i : Fin L, ∀ n, s N i.castSucc ≤ n → n < s N i.succ →
        (Q N).coeff n = (εBlock i ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) := fun N hN ↦ by
    have hN3 := hS'_sub hN; have hN2 := hS₃_sub hN3
    have hεN : ε_raw N hN2 = εBlock := by simpa only [εfun, hN2, ↓reduceDIte] using hε_eq N hN3
    simp only [s, hN2, ↓reduceDIte]
    exact ⟨(hS₂_sub hN2).2, hs_mono N hN2, hs0 N hN2, hsL N hN2, hdvdL N hN2, hdvdR N hN2,
      hεN ▸ hreal N hN2, hεN ▸ hpat N hN2⟩
  have hσ0 : σ 0 = 0 := tendsto_nhds_unique (hσ_coord 0) <| tendsto_const_nhds.congr' <| by
    rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun N hN ↦ by simp [(hs_all N hN).2.2.1]
  have hσL : σ ⟨L, Nat.lt_succ_self L⟩ = 1 := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 + (1 : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S') (nhds (1 + 0)) :=
      tendsto_const_nhds.add
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left)
    rw [add_zero] at h1
    refine tendsto_nhds_unique (hσ_coord ⟨L, Nat.lt_succ_self L⟩) (h1.congr' ?_)
    rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun N hN ↦ by
      have hDN := (hs_all N hN).1; have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [(hs_all N hN).2.2.2.1]; push_cast; field_simp
  have hσ_mono : Monotone σ := fun j₁ j₂ hj ↦
    le_of_tendsto_of_tendsto (hσ_coord j₁) (hσ_coord j₂) <|
      Filter.eventually_inf_principal.mpr <| Filter.Eventually.of_forall fun N hN ↦
        div_le_div_of_nonneg_right (by exact_mod_cast (hs_all N hN).2.1.monotone hj)
          (Nat.cast_nonneg N)
  exact ⟨S', hS'_sub.trans (hS₃_sub.trans (hS₂_sub.trans Set.inter_subset_left)), hS'_inf,
    L, hL1, hLD, εBlock, hεR, s, σ, hσ0, hσL, hσ_mono, hσ_coord, hs_all⟩

/-- Asymptotic structural decomposition of polynomials with bounded unit-circle real-part zero
count into `l ≤ D` periodic blocks up to an `o(N)`-sparse bounded-coefficient error polynomial. -/
theorem structurelem (R : Finset ℤ) (d : ℕ) :
    ∃ D : ℕ, ∃ hD : 2 ≤ D, D = structurePeriod R d ∧ Even D ∧
      ∀ (S : Set ℕ), S.Infinite → ∀ (Q : ℕ → ℂ[X]),
        (∀ N ∈ S, (Q N).natDegree = N ∧
          (∀ n ≤ N, ∃ c ∈ R, (Q N).coeff n = (c : ℂ)) ∧
          trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d) →
        ∃ S' ⊆ S, S'.Infinite ∧ ∃ l : ℕ, 1 ≤ l ∧ l ≤ D ∧
          ∃ ρ : Fin (l + 1) → ℝ,
            StrictMono ρ ∧ ρ 0 = 0 ∧ ρ ⟨l, Nat.lt_succ_self l⟩ = 1 ∧
          ∃ ε : Fin l → Fin D → ℤ, (∀ j m, ε j m ∈ R) ∧
          ∃ E : ℕ → ℂ[X],
            (∀ N ∈ S', ∀ j : Fin l, ∀ m : Fin D,
              ∃ n ≤ N, n % D = m.val ∧ (Q N).coeff n = (ε j m : ℂ)) ∧
            (∀ N ∈ S', Q N =
              ∑ j : Fin l,
                (∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
                  C (ε j ⟨n % D, Nat.mod_lt n (lt_of_lt_of_le Nat.zero_lt_two hD)⟩ : ℂ) * X ^ n) +
                E N) ∧
            Filter.Tendsto (fun N : ℕ ↦ ((E N).support.card : ℝ) / (N : ℝ))
              (Filter.atTop ⊓ Filter.principal S') (nhds 0) ∧
            ∀ N n, ‖(E N).coeff n‖ ≤ 2 * ((R.sup fun r ↦ Int.natAbs r : ℕ) : ℝ) := by
  classical
  obtain ⟨D, hD, hD_eq, hDeven, hblock⟩ := exists_periodic_block_subseq R d
  have hDpos : 0 < D := lt_of_lt_of_le Nat.zero_lt_two hD
  refine ⟨D, hD, hD_eq, hDeven, fun S hS Q hQ ↦ ?_⟩
  obtain ⟨S', hS'_sub, hS'_inf, L, hL1, hLD, εBlock, hεR, s, σ, hσ0, hσL, hσ_mono, hσ_lim, hs⟩ :=
    hblock S hS Q hQ
  let V : Finset ℝ := Finset.univ.image σ
  have h0V : (0 : ℝ) ∈ V := hσ0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have h1V : (1 : ℝ) ∈ V := hσL ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hVcard_ge : 2 ≤ V.card := (show 2 = ({0, 1} : Finset ℝ).card by simp).trans_le
    (Finset.card_le_card fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ h0V) fun h ↦ Finset.mem_singleton.mp h ▸ h1V)
  have hVcard_le : V.card ≤ L + 1 := Finset.card_image_le.trans (by simp)
  let l := V.card - 1; have hVcard : V.card = l + 1 := by omega
  let ρ : Fin (l + 1) → ℝ := fun j ↦ V.orderEmbOfFin hVcard j
  have hρ_mono : StrictMono ρ := (V.orderEmbOfFin hVcard).strictMono
  have hV_bounds : ∀ x ∈ V, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact ⟨hσ0 ▸ hσ_mono (Fin.zero_le i), hσL ▸ hσ_mono (Nat.le_of_lt_succ i.isLt)⟩
  have hρ0 : ρ 0 = 0 := by
    change V.orderEmbOfFin hVcard ⟨0, Nat.succ_pos l⟩ = 0
    rw [Finset.orderEmbOfFin_zero hVcard (Nat.succ_pos l)]
    exact le_antisymm (Finset.min'_le V 0 h0V) (Finset.le_min' V _ _ fun x hx ↦ (hV_bounds x hx).1)
  have hρl : ρ ⟨l, Nat.lt_succ_self l⟩ = 1 := by
    change V.orderEmbOfFin hVcard ⟨l + 1 - 1, Nat.sub_lt (Nat.succ_pos l) Nat.zero_lt_one⟩ = 1
    rw [Finset.orderEmbOfFin_last hVcard (Nat.succ_pos l)]
    exact le_antisymm (Finset.max'_le V _ _ fun x hx ↦ (hV_bounds x hx).2) (Finset.le_max' V 1 h1V)
  have hρ_nonneg : ∀ j, 0 ≤ ρ j := fun j ↦ hρ0 ▸ hρ_mono.monotone (Fin.zero_le j)
  have hex_k : ∀ j : Fin l,
      ∃ k : Fin L, σ k.castSucc = ρ j.castSucc ∧ σ k.succ = ρ j.succ := fun j ↦ by
    let upSet := Finset.univ.filter fun r : Fin (L + 1) ↦ ρ j.succ ≤ σ r
    have hL_up : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ∈ upSet := by
      simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and, hσL]
      exact hρl ▸ hρ_mono.monotone (Nat.le_of_lt_succ j.succ.isLt)
    let rmin := upSet.min' ⟨_, hL_up⟩
    have hrmin_ge : ρ j.succ ≤ σ rmin := (Finset.mem_filter.mp (upSet.min'_mem _)).2
    have hrmin_pos : 0 < rmin.val := by
      by_contra h0; have : rmin = 0 := Fin.ext (by dsimp; omega)
      rw [this, hσ0] at hrmin_ge
      linarith [hρ_mono (show (0 : Fin (l + 1)) < j.succ by simp [Fin.lt_def]), hρ0]
    let k : Fin L := ⟨rmin.val - 1, by omega⟩
    have hk_succ : k.succ = rmin := Fin.ext (by dsimp [k]; omega)
    have hsucc_eq : σ k.succ = ρ j.succ := by
      rw [hk_succ]; rcases Finset.mem_image.mp (V.orderEmbOfFin_mem hVcard j.succ) with ⟨m', _, hm'⟩
      change σ m' = ρ j.succ at hm'
      exact le_antisymm ((hσ_mono (Finset.min'_le upSet m' (by simp [upSet, hm']))).trans_eq hm')
        hrmin_ge
    have hcast_lt : σ k.castSucc < ρ j.succ := by
      by_contra hge; push Not at hge
      have hle : rmin ≤ k.castSucc := Finset.min'_le upSet k.castSucc (by simp [upSet, hge])
      rw [← hk_succ] at hle; simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hle; omega
    have hcast_eq : σ k.castSucc = ρ j.castSucc := by
      have hVmem : σ k.castSucc ∈ Set.range (V.orderEmbOfFin hVcard) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hVmem with ⟨t, ht⟩; change ρ t = σ k.castSucc at ht
      have ht_lt : t < j.succ := hρ_mono.lt_iff_lt.mp (ht.symm ▸ hcast_lt)
      have hle1 : σ k.castSucc ≤ ρ j.castSucc := ht ▸ hρ_mono.monotone (by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at ht_lt ⊢; omega)
      rcases Finset.mem_image.mp (V.orderEmbOfFin_mem hVcard j.castSucc) with ⟨m, _, hm⟩
      change σ m = ρ j.castSucc at hm
      have hm_lt : m < rmin := by
        by_contra hge; push Not at hge
        have : ρ j.succ ≤ ρ j.castSucc := hrmin_ge.trans ((hσ_mono hge).trans_eq hm)
        linarith [hρ_mono (show j.castSucc < j.succ by simp [Fin.lt_def])]
      exact le_antisymm hle1 (hm ▸ hσ_mono (by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, k] at hm_lt ⊢; omega))
    exact ⟨k, hcast_eq, hsucc_eq⟩
  choose k hk_cast hk_succ using hex_k
  let ε : Fin l → Fin D → ℤ := fun j ↦ εBlock (k j)
  let MPoly : ℕ → ℂ[X] := fun N ↦ ∑ j : Fin l,
    ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
      C (ε j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) * X ^ n
  let E : ℕ → ℂ[X] := fun N ↦ if N ∈ S' then Q N - MPoly N else 0
  have hIoo_disj := disjoint_Ioo_floor_ceil hρ_mono (hρ0 ▸ le_rfl)
  have hMPoly_coeff : ∀ (N n : ℕ),
      (∀ j : Fin l, n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊ →
        (MPoly N).coeff n = (ε j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) ∧
      ((∀ j : Fin l, n ∉ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊) →
        (MPoly N).coeff n = 0) := fun N n ↦ by
    have hsum : (MPoly N).coeff n = ∑ j : Fin l,
        if n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊ then
          (ε j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) else 0 := by
      dsimp only [MPoly]; rw [finsetSum_coeff]
      exact Finset.sum_congr rfl fun j _ ↦ coeff_sum_C_X_pow _ _ n
    rw [hsum]
    refine ⟨fun j hj ↦ (Finset.sum_eq_single j (fun j' _ hj' ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_left.mp (hIoo_disj N hj'.symm) hj))
      fun h ↦ absurd (Finset.mem_univ j) h).trans (by simp [hj]),
      fun hall ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hall j)⟩
  let M_R : ℝ := ((R.sup fun r ↦ Int.natAbs r : ℕ) : ℝ)
  have hR_bound : ∀ c ∈ R, ‖(c : ℂ)‖ ≤ M_R := fun c hc ↦ by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) hc)
  have hE_norm : ∀ N n, ‖(E N).coeff n‖ ≤ 2 * M_R := fun N n ↦ by
    have hM0 : 0 ≤ M_R := Nat.cast_nonneg _
    by_cases hN : N ∈ S'
    · simp only [E, hN, ↓reduceIte, coeff_sub]
      have hQ_le : ‖(Q N).coeff n‖ ≤ M_R := by
        rcases hQ N (hS'_sub hN) with ⟨hdeg, hcoeff, _⟩
        by_cases hn : n ≤ N
        · rcases hcoeff n hn with ⟨c, hcR, hc⟩; rw [hc]; exact hR_bound c hcR
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact hM0
      have hM_le : ‖(MPoly N).coeff n‖ ≤ M_R := by
        by_cases hex : ∃ j : Fin l, n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊
        · rcases hex with ⟨j, hj⟩; rw [(hMPoly_coeff N n).1 j hj]; exact hR_bound _ (hεR (k j) _)
        · push Not at hex; rw [(hMPoly_coeff N n).2 hex, norm_zero]; exact hM0
      linarith [norm_sub_le ((Q N).coeff n) ((MPoly N).coeff n)]
    · simp only [E, hN, ↓reduceIte, coeff_zero, norm_zero]; linarith
  have hE_card : Filter.Tendsto (fun N : ℕ ↦ ((E N).support.card : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S') (nhds 0) := by
    let aG : ℕ → Fin l → ℕ := fun N j ↦ max (s N (k j).castSucc) (⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1)
    let bG : ℕ → Fin l → ℕ := fun N j ↦ min (s N (k j).succ) ⌈ρ j.succ * (N : ℝ)⌉₊
    let G : ℕ → Fin l → Finset ℕ := fun N j ↦ Finset.Ico (aG N j) (bG N j)
    have hG_lim : ∀ j : Fin l, Filter.Tendsto (fun N : ℕ ↦ ((G N j).card : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S') (nhds (ρ j.succ - ρ j.castSucc)) := fun j ↦ by
      have ha : Filter.Tendsto (fun N : ℕ ↦ (aG N j : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S') (nhds (ρ j.castSucc)) := by
        have h := ((hk_cast j ▸ hσ_lim (k j).castSucc).max
          ((tendsto_floor_ceil_div (hρ_nonneg j.castSucc)).1.mono_left inf_le_left))
        rw [max_self] at h
        exact h.congr' (Filter.Eventually.of_forall fun N ↦ by
          simp only [aG, Nat.cast_max, max_div_div_right (Nat.cast_nonneg N)])
      have hb : Filter.Tendsto (fun N : ℕ ↦ (bG N j : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S') (nhds (ρ j.succ)) := by
        have h := ((hk_succ j ▸ hσ_lim (k j).succ).min
          ((tendsto_floor_ceil_div (hρ_nonneg j.succ)).2.mono_left inf_le_left))
        rw [min_self] at h
        exact h.congr' (Filter.Eventually.of_forall fun N ↦ by
          simp only [bG, Nat.cast_min, min_div_div_right (Nat.cast_nonneg N)])
      have hdiff := (hb.sub ha).max (tendsto_const_nhds (x := (0 : ℝ)))
      rw [max_eq_left (sub_nonneg.mpr (hρ_mono (by simp [Fin.lt_def])).le)] at hdiff
      refine hdiff.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
      simp only [G, Nat.card_Ico]; by_cases hle : aG N j ≤ bG N j
      · rw [Nat.cast_sub hle, sub_div, max_eq_left (sub_nonneg.mpr
          (div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg N)))]
      · push Not at hle; rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero, zero_div,
          max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hle.le)
            (Nat.cast_nonneg N)))]
    have htele : ∑ j : Fin l, (ρ j.succ - ρ j.castSucc) = 1 := by
      let g : ℕ → ℝ := fun i ↦ if hi : i ≤ l then ρ ⟨i, by omega⟩ else 0
      have hcongr : ∑ j : Fin l, (ρ j.succ - ρ j.castSucc) =
          ∑ i ∈ Finset.range l, (g (i + 1) - g i) := by
        have hstep : ∑ j : Fin l, (ρ j.succ - ρ j.castSucc) =
            ∑ j : Fin l, (g (j.val + 1) - g j.val) :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [g, j.isLt.le, Nat.succ_le_of_lt j.isLt, ↓reduceDIte]; rfl
        rw [hstep, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i) l]
      have hsum' : ∀ m, ∑ i ∈ Finset.range m, (g (i + 1) - g i) = g m - g 0 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hcongr, hsum' l]
      simp only [g, le_rfl, ↓reduceDIte, Nat.zero_le]
      exact (congrArg₂ (· - ·) hρl hρ0).trans (sub_zero 1)
    have hup : Filter.Tendsto
        (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ) - ∑ j : Fin l, ((G N j).card : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S') (nhds 0) := by
      have hN1 : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S') (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h
        refine (h.mono_left inf_le_left).congr' (Filter.eventually_inf_principal.mpr
          (Filter.Eventually.of_forall fun N hN ↦ ?_))
        have hDN := (hs N hN).1; have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        push_cast; field_simp
      have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hG_lim j
      rw [htele] at hsum; simpa using hN1.sub hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Filter.Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    rw [Filter.eventually_inf_principal]; refine Filter.Eventually.of_forall fun N hN ↦ ?_
    have hG_sub : ∀ j : Fin l,
        G N j ⊆ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊ := fun j n hn ↦ by
      simp only [G, aG, bG, Finset.mem_Ico, Finset.mem_Ioo] at hn ⊢; omega
    have hU_disj : Disjoint (E N).support (Finset.univ.biUnion (G N)) := by
      rw [Finset.disjoint_right]; intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨j, _, hnj⟩
      rw [Polynomial.mem_support_iff, not_not]; simp only [E, hN, ↓reduceIte, coeff_sub]
      simp only [G, aG, bG, Finset.mem_Ico] at hnj
      rw [(hs N hN).2.2.2.2.2.2.2 (k j) n (by omega) (by omega),
        (hMPoly_coeff N n).1 j (hG_sub j (Finset.mem_Ico.mpr hnj)), sub_self]
    have hsub_rng : (E N).support ∪ Finset.univ.biUnion (G N) ⊆ Finset.range (N + 1) := by
      intro n hn; rw [Finset.mem_range]
      rcases Finset.mem_union.mp hn with hnE | hnG
      · rw [Polynomial.mem_support_iff] at hnE; by_contra hgt; apply hnE
        simp only [E, hN, ↓reduceIte, coeff_sub]
        have hQ0 : (Q N).coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [(hQ N (hS'_sub hN)).1]; omega)
        have hM0 : (MPoly N).coeff n = 0 := (hMPoly_coeff N n).2 fun j hj ↦ by
          rw [mem_Ioo_floor_ceil_iff (mul_nonneg (hρ_nonneg _) (Nat.cast_nonneg N))] at hj
          have hle1 : ρ j.succ ≤ 1 := hρl ▸ hρ_mono.monotone (by simp [Fin.le_def])
          have : (n : ℝ) < (N : ℝ) := hj.2.trans_le (by
            simpa using mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg N))
          have : n < N := by exact_mod_cast this
          omega
        rw [hQ0, hM0, sub_self]
      · rcases Finset.mem_biUnion.mp hnG with ⟨j, _, hnj⟩
        simp only [G, bG, Finset.mem_Ico] at hnj
        have : s N (k j).succ ≤ N + 1 :=
          (hs N hN).2.2.2.1 ▸ (hs N hN).2.1.monotone (by simp [Fin.le_def])
        omega
    have hcard_le : (E N).support.card + ∑ j : Fin l, (G N j).card ≤ N + 1 := calc
      (E N).support.card + ∑ j : Fin l, (G N j).card
          = ((E N).support ∪ Finset.univ.biUnion (G N)).card := by
            rw [Finset.card_union_of_disjoint hU_disj, Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
              (hIoo_disj N hne).mono (hG_sub j₁) (hG_sub j₂)]
      _ ≤ (Finset.range (N + 1)).card := Finset.card_le_card hsub_rng
      _ = N + 1 := Finset.card_range _
    rw [← Finset.sum_div, le_sub_iff_add_le, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg N)
  exact ⟨S', hS'_sub, hS'_inf, l, by omega, by omega, ρ, hρ_mono, hρ0, hρl, ε,
    fun j m ↦ hεR (k j) m, E, fun N hN j m ↦ (hs N hN).2.2.2.2.2.2.1 (k j) m,
    fun N hN ↦ by simp only [E, hN, ↓reduceIte, MPoly]; ring, hE_card, hE_norm⟩

end

end Papers.arxiv_2312_04454
