module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.ReedMullerFootprint

/-!
# Radix Downsets and Monomial Compression Helpers

This module provides downset primitives (`expWeight`, `complExp`, `IsDownset`, `radixDownset`),
radix-sum comparison lemmas (`powSum`, `sum_powSum_radixDownset_le`), and the 1D/2D compression
operators (`compressCoord`, `compress2D`) used in the Clements–Lindström theorem
(`Papers/arxiv-2305.05157/ReedMullerDownset.lean`).

## Main declarations

* `expWeight`, `complExp`, `IsDownset`, `radixDownset`: Downsets in $\{0, \ldots, q - 1\}^m$ and
  the canonical initial segment in radix order.
* `card_radixDownset`, `radixDownset_eq_of_card`, `isDownset_radixDownset`: Basic properties of
  `radixDownset`.
* `compressCoord`, `compressCoord_props`: Coordinatewise 1D compression step.
* `compress2D`, `compress2D_props`: Two-coordinate 2D compression step.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.1,
  `\label{theorem:RMqChainedMatrix}`): `IsDownset`, `radixDownset`, `compressCoord`, `compress2D`.
-/

public section

open Finset Function Matrix MvPolynomial Polynomial Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section RadixCompressionHelpers

/-- Coordinate sum (degree/weight) of an exponent tuple `u : Fin m → ℕ`. -/
def expWeight (m : ℕ) (u : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, u i

@[simp]
theorem expWeight_snoc (m : ℕ) (u' : Fin m → ℕ) (c : ℕ) :
    expWeight (m + 1) (Fin.snoc u' c) = expWeight m u' + c := by
  simp only [expWeight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem expWeight_eq_sum (m : ℕ) (u : Fin m → ℕ) : expWeight m u = ∑ i : Fin m, u i := by
  simp only [expWeight]

/-- Digitwise complement $u^c(i) = q - 1 - u(i)$ in $\{0, \ldots, q - 1\}^m$. -/
def complExp (q m : ℕ) (u : Fin m → ℕ) : Fin m → ℕ :=
  fun i ↦ q - 1 - u i

@[simp]
theorem complExp_apply (q m : ℕ) (u : Fin m → ℕ) (i : Fin m) :
    complExp q m u i = q - 1 - u i := by
  simp only [complExp]

/-- A subset $S \subseteq \{0, \ldots, q - 1\}^m$ is a **downset** if $u \in S$ and $v \le u$
coordinatewise implies $v \in S$. -/
def IsDownset (q m : ℕ) (S : Finset (Fin m → ℕ)) : Prop :=
  S ⊆ reducedExponents q m ∧ ∀ u ∈ S, ∀ v : Fin m → ℕ, (∀ i, v i ≤ u i) → v ∈ S

theorem isDownset_iff {q m : ℕ} {S : Finset (Fin m → ℕ)} :
    IsDownset q m S ↔
      S ⊆ reducedExponents q m ∧ ∀ u ∈ S, ∀ v : Fin m → ℕ, (∀ i, v i ≤ u i) → v ∈ S := by
  simp only [IsDownset]

theorem isDownset_mk {q m : ℕ} {S : Finset (Fin m → ℕ)}
    (h1 : S ⊆ reducedExponents q m)
    (h2 : ∀ u ∈ S, ∀ v : Fin m → ℕ, (∀ i, v i ≤ u i) → v ∈ S) :
    IsDownset q m S :=
  isDownset_iff.mpr ⟨h1, h2⟩

theorem IsDownset.subset {q m : ℕ} {S : Finset (Fin m → ℕ)} (hS : IsDownset q m S) :
    S ⊆ reducedExponents q m :=
  (isDownset_iff.mp hS).1

theorem IsDownset.down {q m : ℕ} {S : Finset (Fin m → ℕ)} (hS : IsDownset q m S)
    {u : Fin m → ℕ} (hu : u ∈ S) {v : Fin m → ℕ} (hle : ∀ i, v i ≤ u i) : v ∈ S :=
  (isDownset_iff.mp hS).2 u hu v hle

/-- Initial segment of $\{0, \ldots, q - 1\}^m$ of size $\min(N, q^m)$ in radix order. -/
def radixDownset (q m N : ℕ) : Finset (Fin m → ℕ) :=
  (reducedExponents q m).filter fun u ↦ radixVal q m u < N

@[simp]
theorem mem_radixDownset_iff {q m N : ℕ} {u : Fin m → ℕ} :
    u ∈ radixDownset q m N ↔ u ∈ reducedExponents q m ∧ radixVal q m u < N := by
  simp only [radixDownset, Finset.mem_filter]

@[simp]
theorem radixDownset_zero (q m : ℕ) : radixDownset q m 0 = ∅ := by
  ext u; simp [mem_radixDownset_iff]

theorem radixDownset_pow (q m : ℕ) : radixDownset q m (q ^ m) = reducedExponents q m := by
  ext u
  rw [mem_radixDownset_iff, and_iff_left_iff_imp]
  intro hu
  exact radixVal_lt_pow m (mem_reducedExponents_iff.mp hu)

theorem complExp_mem_reducedExponents {q m : ℕ} {u : Fin m → ℕ}
    (hu : u ∈ reducedExponents q m) :
    complExp q m u ∈ reducedExponents q m := by
  rw [mem_reducedExponents_iff] at hu ⊢
  intro i
  have hi := hu i
  dsimp [complExp]
  omega

theorem complExp_involutive {q m : ℕ} {u : Fin m → ℕ} (hu : u ∈ reducedExponents q m) :
    complExp q m (complExp q m u) = u := by
  rw [mem_reducedExponents_iff] at hu
  ext i
  have hi := hu i
  dsimp [complExp]
  omega

theorem expWeight_complExp {q m : ℕ} {u : Fin m → ℕ} (hu : u ∈ reducedExponents q m) :
    expWeight m (complExp q m u) + expWeight m u = m * (q - 1) := by
  rw [mem_reducedExponents_iff] at hu
  dsimp [expWeight, complExp]
  rw [← Finset.sum_add_distrib]
  calc
    ∑ i : Fin m, (q - 1 - u i + u i) = ∑ _i : Fin m, (q - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hu i
        omega
    _ = m * (q - 1) := by simp

theorem radixVal_complExp_add {q : ℕ} (hq : 1 ≤ q) :
    ∀ (m : ℕ) {u : Fin m → ℕ}, (∀ i, u i < q) →
      radixVal q m (complExp q m u) + radixVal q m u = q ^ m - 1
  | 0, _, _ => by simp [radixVal_zero_vars]
  | m + 1, u, hu => by
      have hpref := radixVal_complExp_add hq m fun j ↦ hu j.castSucc
      have hlast : u (Fin.last m) ≤ q - 1 := Nat.le_pred_of_lt (hu (Fin.last m))
      have hcompl_eq : (fun j : Fin m ↦ complExp q (m + 1) u j.castSucc) =
          complExp q m (fun j ↦ u j.castSucc) := rfl
      have hpow_pos : 1 ≤ q ^ m := Nat.one_le_pow m q hq
      have hmul_sum : (q - 1 - u (Fin.last m)) * q ^ m + u (Fin.last m) * q ^ m =
          (q - 1) * q ^ m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlast]
      have hpow_eq : (q - 1) * q ^ m + (q ^ m - 1) = q ^ (m + 1) - 1 := by
        zify [hq, hpow_pos, Nat.one_le_pow (m + 1) q hq]
        rw [pow_succ']
        ring
      change radixVal q (m + 1) (complExp q (m + 1) u) + radixVal q (m + 1) u = q ^ (m + 1) - 1
      rw [radixVal_def, radixVal_def]
      dsimp only [complExp]
      rw [show (fun j : Fin m ↦ q - 1 - u j.castSucc) =
          complExp q m (fun j ↦ u j.castSucc) from rfl]
      omega

theorem isDownset_radixDownset (q m N : ℕ) : IsDownset q m (radixDownset q m N) := by
  refine ⟨Finset.filter_subset _ _, fun u hu v hle ↦ ?_⟩
  simp only [radixDownset, Finset.mem_filter, mem_reducedExponents_iff] at hu ⊢
  refine ⟨fun i ↦ lt_of_le_of_lt (hle i) (hu.1 i), ?_⟩
  exact lt_of_le_of_lt (radixVal_le_of_forall_le m hle) hu.2

theorem radixDownset_subset (q m N : ℕ) : radixDownset q m N ⊆ reducedExponents q m :=
  (isDownset_radixDownset q m N).1

private lemma image_radixVal_reducedExponents (q m : ℕ) :
    (reducedExponents q m).image (radixVal q m) = Finset.range (q ^ m) := by
  have hinj : Set.InjOn (radixVal q m) ↑(reducedExponents q m) := by
    intro a ha b hb heq
    exact radixVal_injective m (mem_reducedExponents_iff.mp ha)
      (mem_reducedExponents_iff.mp hb) heq
  have hsub : (reducedExponents q m).image (radixVal q m) ⊆ Finset.range (q ^ m) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr (radixVal_lt_pow m (mem_reducedExponents_iff.mp hu))
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj, card_reducedExponents, Finset.card_range]

private lemma exists_reducedExponent_radixVal_eq {q m k : ℕ} (hk : k < q ^ m) :
    ∃ u ∈ reducedExponents q m, radixVal q m u = k := by
  have hk_img : k ∈ (reducedExponents q m).image (radixVal q m) := by
    rw [image_radixVal_reducedExponents]
    exact Finset.mem_range.mpr hk
  exact Finset.mem_image.mp hk_img

/-- Exact cardinality of `radixDownset q m N` when $N \le q^m$. -/
theorem card_radixDownset {q m N : ℕ} (hN : N ≤ q ^ m) :
    #(radixDownset q m N) = N := by
  have hinj : Set.InjOn (radixVal q m) ↑(radixDownset q m N) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, radixDownset, Finset.mem_filter] at ha hb
    exact radixVal_injective m (mem_reducedExponents_iff.mp ha.1)
      (mem_reducedExponents_iff.mp hb.1) heq
  have himg : (radixDownset q m N).image (radixVal q m) = Finset.range N := by
    ext k
    simp only [Finset.mem_image, radixDownset, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨u, ⟨_, hlt⟩, rfl⟩
      exact hlt
    · intro hk
      obtain ⟨u, hu, hval⟩ := exists_reducedExponent_radixVal_eq (lt_of_lt_of_le hk hN)
      exact ⟨u, ⟨hu, hval.symm ▸ hk⟩, hval⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

theorem radixDownset_eq_of_card {q m : ℕ} {S : Finset (Fin m → ℕ)}
    (hS : S ⊆ reducedExponents q m)
    (hord : ∀ u ∈ S, ∀ w ∈ reducedExponents q m \ S, radixVal q m u < radixVal q m w) :
    S = radixDownset q m (#S) := by
  have hcard_le : #S ≤ q ^ m := by
    calc
      #S ≤ #(reducedExponents q m) := Finset.card_le_card hS
      _ = q ^ m := card_reducedExponents q m
  suffices hsub : S ⊆ radixDownset q m (#S) from
    Finset.eq_of_subset_of_card_le hsub (by rw [card_radixDownset hcard_le])
  intro u hu
  refine Finset.mem_filter.mpr ⟨hS hu, ?_⟩
  by_contra hge
  push Not at hge
  have hsub : radixDownset q m (#S) ⊆ S := by
    intro w hw
    simp only [radixDownset, Finset.mem_filter] at hw
    by_contra hwS
    have hlt := hord u hu w (Finset.mem_sdiff.mpr ⟨hw.1, hwS⟩)
    omega
  have heq_set : radixDownset q m (#S) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_radixDownset hcard_le])
  rw [← heq_set] at hu
  simp only [radixDownset, Finset.mem_filter] at hu
  omega

private lemma sum_inter_add_sum_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℕ) :
    (∑ u ∈ A ∩ B, f u) + (∑ u ∈ A \ B, f u) = ∑ u ∈ A, f u := by
  rw [add_comm,
    ← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
    Finset.sdiff_union_inter]

private lemma card_le_pow_of_subset_reducedExponents {q m : ℕ} {S : Finset (Fin m → ℕ)}
    (hS : S ⊆ reducedExponents q m) : #S ≤ q ^ m := by
  calc
    #S ≤ #(reducedExponents q m) := Finset.card_le_card hS
    _ = q ^ m := card_reducedExponents q m

/-- Generalized place-value sum $\sum_{i=0}^{m-1} u_i q^{f(i)}$. -/
def powSum (q : ℕ) {m : ℕ} (f : Fin m → ℕ) (u : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, u i * q ^ f i

theorem powSum_def (q : ℕ) {m : ℕ} (f : Fin m → ℕ) (u : Fin m → ℕ) :
    powSum q f u = ∑ i : Fin m, u i * q ^ f i := by
  simp only [powSum]

@[simp]
theorem radixVal_pair (q : ℕ) (p : Fin 2 → ℕ) : radixVal q 2 p = p 1 * q + p 0 := by
  rw [radixVal_def, radixVal_def, radixVal_zero_vars, add_zero, pow_one, pow_zero, mul_one]
  rfl

theorem radixVal_eq_sum (q : ℕ) :
    ∀ (m : ℕ) (u : Fin m → ℕ), radixVal q m u = powSum q (fun i ↦ i.1) u
  | 0, _ => by simp [radixVal_zero_vars, powSum]
  | m + 1, u => by
      have hih := radixVal_eq_sum q m (fun j ↦ u j.castSucc)
      rw [radixVal_def, hih]
      simp only [powSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      ring

theorem radixVal_insertNth (q m : ℕ) (i : Fin (m + 1)) (c : ℕ) (u' : Fin m → ℕ) :
    radixVal q (m + 1) (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c u') =
      c * q ^ i.1 + powSum q (fun j ↦ (i.succAbove j).1) u' := by
  rw [radixVal_eq_sum]
  dsimp [powSum]
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem expWeight_insertNth (m : ℕ) (i : Fin (m + 1)) (c : ℕ) (u' : Fin m → ℕ) :
    expWeight (m + 1) (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c u') =
      c + expWeight m u' := by
  dsimp [expWeight]
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem eq_insertNth {m : ℕ} (i : Fin (m + 1)) (u : Fin (m + 1) → ℕ) :
    i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) (u i) (fun j ↦ u (i.succAbove j)) = u := by
  ext k
  refine Fin.succAboveCases i (by simp) (fun j ↦ by simp) k

theorem insertNth_injective {m : ℕ} (i : Fin (m + 1)) (c : ℕ) :
    Function.Injective (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) := by
  intro u₁ u₂ h
  ext j
  simpa using congrFun h (i.succAbove j)

private lemma powSum_lt_pow_last {q : ℕ} (hq : 1 ≤ q) :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℕ) (_hf : StrictMono f) (u : Fin m → ℕ),
      (∀ j : Fin m, u j < q) →
      powSum q (fun j : Fin m ↦ f j.castSucc) u < q ^ f (Fin.last m)
  | 0, f, _, _, _ => by
      dsimp [powSum]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Nat.pow_pos hq
  | m + 1, f, hf, u, hu => by
      have hf_pref : StrictMono (fun j : Fin (m + 1) ↦ f j.castSucc) :=
        fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hih := powSum_lt_pow_last hq m (fun j : Fin (m + 1) ↦ f j.castSucc) hf_pref
        (fun r ↦ u r.castSucc) (fun r ↦ hu r.castSucc)
      have hlast : u (Fin.last m) ≤ q - 1 := Nat.le_pred_of_lt (hu (Fin.last m))
      have hgap : f (Fin.last m).castSucc + 1 ≤ f (Fin.last (m + 1)) :=
        hf (Fin.castSucc_lt_last (Fin.last m))
      have hpow_le : q ^ (f (Fin.last m).castSucc + 1) ≤ q ^ f (Fin.last (m + 1)) :=
        Nat.pow_le_pow_right hq hgap
      dsimp [powSum] at hih ⊢
      rw [Fin.sum_univ_castSucc]
      calc
        (∑ x : Fin m, u x.castSucc * q ^ f x.castSucc.castSucc) +
            u (Fin.last m) * q ^ f (Fin.last m).castSucc
          < q ^ f (Fin.last m).castSucc + (q - 1) * q ^ f (Fin.last m).castSucc := by
              exact Nat.add_lt_add_of_lt_of_le hih (Nat.mul_le_mul_right _ hlast)
        _ = (1 + (q - 1)) * q ^ f (Fin.last m).castSucc := by ring
        _ = q * q ^ f (Fin.last m).castSucc := by rw [add_comm, Nat.sub_add_cancel hq]
        _ = q ^ (f (Fin.last m).castSucc + 1) := (pow_succ' q _).symm
        _ ≤ q ^ f (Fin.last (m + 1)) := hpow_le

private lemma powSum_strictMono_of_radixVal {q : ℕ} (hq : 1 ≤ q) :
    ∀ {m : ℕ} {f : Fin m → ℕ} (_hf : StrictMono f) {u v : Fin m → ℕ},
      u ∈ reducedExponents q m → v ∈ reducedExponents q m →
      radixVal q m u < radixVal q m v →
      powSum q f u < powSum q f v
  | 0, f, _, u, v, _, _, hlt => by
      simp [radixVal_zero_vars] at hlt
  | m + 1, f, hf, u, v, hu, hv, hlt => by
      have hu_red := mem_reducedExponents_iff.mp hu
      have hv_red := mem_reducedExponents_iff.mp hv
      let u' : Fin m → ℕ := fun j ↦ u j.castSucc
      let v' : Fin m → ℕ := fun j ↦ v j.castSucc
      have hu'_red : u' ∈ reducedExponents q m := mem_reducedExponents_iff.mpr fun j ↦ hu_red _
      have hv'_red : v' ∈ reducedExponents q m := mem_reducedExponents_iff.mpr fun j ↦ hv_red _
      have hu_val : radixVal q (m + 1) u = u (Fin.last m) * q ^ m + radixVal q m u' :=
        radixVal_def q m u
      have hv_val : radixVal q (m + 1) v = v (Fin.last m) * q ^ m + radixVal q m v' :=
        radixVal_def q m v
      have hu'_lt : radixVal q m u' < q ^ m := radixVal_lt_pow m fun j ↦ hu_red _
      have hv'_lt : radixVal q m v' < q ^ m := radixVal_lt_pow m fun j ↦ hv_red _
      have hlast_le : u (Fin.last m) ≤ v (Fin.last m) := by
        by_contra hgt
        push Not at hgt
        have hmul : (v (Fin.last m) + 1) * q ^ m ≤ u (Fin.last m) * q ^ m :=
          Nat.mul_le_mul_right _ hgt
        have hdist : (v (Fin.last m) + 1) * q ^ m = v (Fin.last m) * q ^ m + q ^ m := by ring
        rw [hu_val, hv_val] at hlt
        omega
      dsimp [powSum]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rcases eq_or_lt_of_le hlast_le with hlast_eq | hlast_lt
      · have hpref_val_lt : radixVal q m u' < radixVal q m v' := by
          rw [hu_val, hv_val, hlast_eq] at hlt
          omega
        have hf_pref : StrictMono (fun j : Fin m ↦ f j.castSucc) :=
          fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab)
        have hih := powSum_strictMono_of_radixVal hq hf_pref hu'_red hv'_red hpref_val_lt
        dsimp [powSum, u', v'] at hih
        rw [hlast_eq]
        exact Nat.add_lt_add_right hih _
      · have hpref_lt : powSum q (fun j : Fin m ↦ f j.castSucc) u' < q ^ f (Fin.last m) :=
          powSum_lt_pow_last hq m f hf u' (fun j ↦ hu_red _)
        dsimp [powSum, u'] at hpref_lt
        calc
          (∑ x : Fin m, u x.castSucc * q ^ f x.castSucc) +
              u (Fin.last m) * q ^ f (Fin.last m)
            < q ^ f (Fin.last m) + u (Fin.last m) * q ^ f (Fin.last m) :=
                Nat.add_lt_add_right hpref_lt _
          _ = (u (Fin.last m) + 1) * q ^ f (Fin.last m) := by ring
          _ ≤ v (Fin.last m) * q ^ f (Fin.last m) :=
                Nat.mul_le_mul_right _ hlast_lt
          _ ≤ (∑ x : Fin m, v x.castSucc * q ^ f x.castSucc) +
                v (Fin.last m) * q ^ f (Fin.last m) :=
                Nat.le_add_left _ _

theorem sum_powSum_radixDownset_le {q m : ℕ} (hq : 1 ≤ q)
    {f : Fin m → ℕ} (hf : StrictMono f) {S : Finset (Fin m → ℕ)}
    (hS : S ⊆ reducedExponents q m) :
    ∑ u ∈ radixDownset q m (#S), powSum q f u ≤ ∑ u ∈ S, powSum q f u := by
  let R := radixDownset q m (#S)
  have hR_card : #R = #S := card_radixDownset (card_le_pow_of_subset_reducedExponents hS)
  have hsplit_R := (sum_inter_add_sum_sdiff_eq R S (powSum q f)).symm
  have hsplit_S := (sum_inter_add_sum_sdiff_eq S R (powSum q f)).symm
  have hcard_diff : #(R \ S) = #(S \ R) := by
    have h1 := Finset.card_sdiff_add_card_inter R S
    have h2 := Finset.card_sdiff_add_card_inter S R
    rw [Finset.inter_comm] at h2
    omega
  rcases Nat.eq_zero_or_pos #(S \ R) with h0 | hpos
  · have hdiff_S : S \ R = ∅ := Finset.card_eq_zero.mp h0
    have hdiff_R : R \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hsplit_R, hsplit_S, hdiff_R, hdiff_S, Finset.inter_comm S R]
  · obtain ⟨w₀, hw₀, hw₀_min⟩ :=
      Finset.exists_min_image (S \ R) (radixVal q m) (Finset.card_pos.mp hpos)
    simp only [R, radixDownset, Finset.mem_sdiff, Finset.mem_filter] at hw₀
    have hw₀_red := hS hw₀.1
    have hw₀_ge : #S ≤ radixVal q m w₀ := Nat.not_lt.mp fun hlt ↦ hw₀.2 ⟨hw₀_red, hlt⟩
    have hle_diff : ∑ u ∈ R \ S, powSum q f u ≤ ∑ u ∈ S \ R, powSum q f u := by
      calc
        ∑ u ∈ R \ S, powSum q f u ≤ ∑ _u ∈ R \ S, powSum q f w₀ := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            simp only [R, radixDownset, Finset.mem_sdiff, Finset.mem_filter] at hu
            exact le_of_lt (powSum_strictMono_of_radixVal hq hf hu.1.1 hw₀_red
              (lt_of_lt_of_le hu.1.2 hw₀_ge))
        _ = #(R \ S) * powSum q f w₀ := by simp
        _ = #(S \ R) * powSum q f w₀ := by rw [hcard_diff]
        _ ≤ ∑ u ∈ S \ R, powSum q f u := by
            rw [← smul_eq_mul]
            refine Finset.card_nsmul_le_sum (S \ R) _ _ fun u hu ↦ ?_
            have hu_min := hw₀_min u hu
            simp only [R, radixDownset, Finset.mem_sdiff, Finset.mem_filter] at hu
            have hu_red := hS hu.1
            rcases eq_or_lt_of_le hu_min with heq | hlt
            · have hsame : w₀ = u := radixVal_injective m
                (mem_reducedExponents_iff.mp hw₀_red)
                (mem_reducedExponents_iff.mp hu_red) heq
              subst hsame
              exact le_rfl
            · exact le_of_lt (powSum_strictMono_of_radixVal hq hf hw₀_red hu_red hlt)
    rw [hsplit_R, hsplit_S, Finset.inter_comm S R]
    omega

theorem sum_powSum_radixDownset_lt_of_ne {q m : ℕ} (hq : 1 ≤ q)
    {f : Fin m → ℕ} (hf : StrictMono f) {S : Finset (Fin m → ℕ)}
    (hS : S ⊆ reducedExponents q m) (hne : radixDownset q m (#S) ≠ S) :
    ∑ u ∈ radixDownset q m (#S), powSum q f u < ∑ u ∈ S, powSum q f u := by
  let R := radixDownset q m (#S)
  have hR_card : #R = #S := card_radixDownset (card_le_pow_of_subset_reducedExponents hS)
  have hsplit_R := (sum_inter_add_sum_sdiff_eq R S (powSum q f)).symm
  have hsplit_S := (sum_inter_add_sum_sdiff_eq S R (powSum q f)).symm
  have hcard_diff : #(R \ S) = #(S \ R) := by
    have h1 := Finset.card_sdiff_add_card_inter R S
    have h2 := Finset.card_sdiff_add_card_inter S R
    rw [Finset.inter_comm] at h2
    omega
  have hpos : 0 < #(S \ R) := by
    by_contra h0
    have hdiff_empty : S \ R = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub_SR : S ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty
    have hcard_SR : #R ≤ #S := by omega
    exact hne (Finset.eq_of_subset_of_card_le hsub_SR hcard_SR).symm
  obtain ⟨w₀, hw₀, hw₀_min⟩ :=
    Finset.exists_min_image (S \ R) (radixVal q m) (Finset.card_pos.mp hpos)
  simp only [R, radixDownset, Finset.mem_sdiff, Finset.mem_filter] at hw₀
  have hw₀_red := hS hw₀.1
  have hw₀_ge : #S ≤ radixVal q m w₀ := Nat.not_lt.mp fun hlt ↦ hw₀.2 ⟨hw₀_red, hlt⟩
  have hlt_diff : ∑ u ∈ R \ S, powSum q f u < ∑ u ∈ S \ R, powSum q f u := by
    calc
      ∑ u ∈ R \ S, powSum q f u < ∑ _u ∈ R \ S, powSum q f w₀ := by
          refine Finset.sum_lt_sum_of_nonempty
            (Finset.card_pos.mp (by omega)) fun u hu ↦ ?_
          simp only [R, radixDownset, Finset.mem_sdiff, Finset.mem_filter] at hu
          exact powSum_strictMono_of_radixVal hq hf hu.1.1 hw₀_red
            (lt_of_lt_of_le hu.1.2 hw₀_ge)
      _ = #(R \ S) * powSum q f w₀ := by simp
      _ = #(S \ R) * powSum q f w₀ := by rw [hcard_diff]
      _ ≤ ∑ u ∈ S \ R, powSum q f u := by
          rw [← smul_eq_mul]
          refine Finset.card_nsmul_le_sum (S \ R) _ _ fun u hu ↦ ?_
          have hu_min := hw₀_min u hu
          simp only [R, radixDownset, Finset.mem_sdiff, Finset.mem_filter] at hu
          have hu_red := hS hu.1
          rcases eq_or_lt_of_le hu_min with heq | hlt
          · have hsame : w₀ = u := radixVal_injective m
              (mem_reducedExponents_iff.mp hw₀_red)
              (mem_reducedExponents_iff.mp hu_red) heq
            subst hsame
            exact le_rfl
          · exact le_of_lt (powSum_strictMono_of_radixVal hq hf hw₀_red hu_red hlt)
  rw [hsplit_R, hsplit_S, Finset.inter_comm S R]
  omega

/-- Slice of $T$ along coordinate $i$ at value $c$. -/
def sliceCoord (q m : ℕ) (i : Fin (m + 1)) (T : Finset (Fin (m + 1) → ℕ))
    (c : ℕ) : Finset (Fin m → ℕ) :=
  (reducedExponents q m).filter fun u' ↦ i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c u' ∈ T

/-- Coordinate-$i$ Clements–Lindström compression of $T$. -/
def compressCoord (q m : ℕ) (i : Fin (m + 1))
    (T : Finset (Fin (m + 1) → ℕ)) : Finset (Fin (m + 1) → ℕ) :=
  (Finset.range q).biUnion fun c ↦
    (radixDownset q m (#(sliceCoord q m i T c))).image
      (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c)

private lemma sliceCoord_isDownset {q m : ℕ} (i : Fin (m + 1))
    {S : Finset (Fin (m + 1) → ℕ)} (hS : IsDownset q (m + 1) S) (c : ℕ) :
    IsDownset q m (sliceCoord q m i S c) := by
  refine ⟨Finset.filter_subset _ _, fun u' hu' v' hle ↦ ?_⟩
  simp only [sliceCoord, Finset.mem_filter, mem_reducedExponents_iff] at hu' ⊢
  refine ⟨fun j ↦ lt_of_le_of_lt (hle j) (hu'.1 j), ?_⟩
  refine hS.2 _ hu'.2 _ fun k ↦ ?_
  refine Fin.succAboveCases i (by simp) (fun j ↦ by simpa using hle j) k

private lemma sliceCoord_card_anti {q m : ℕ} (i : Fin (m + 1))
    {S : Finset (Fin (m + 1) → ℕ)} (hS : IsDownset q (m + 1) S) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    #(sliceCoord q m i S c₂) ≤ #(sliceCoord q m i S c₁) := by
  refine Finset.card_le_card fun u' hu' ↦ ?_
  simp only [sliceCoord, Finset.mem_filter] at hu' ⊢
  refine ⟨hu'.1, hS.2 _ hu'.2 _ fun k ↦ ?_⟩
  refine Fin.succAboveCases i (by simpa using hc) (fun j ↦ by simp) k

/-- Two-coordinate fiber slice of $T$ along coordinates `j.castSucc` and `Fin.last (m₀ + 1)`. -/
def slice2D (q m₀ : ℕ) (j : Fin (m₀ + 1)) (T : Finset (Fin (m₀ + 2) → ℕ))
    (y_mid : Fin m₀ → ℕ) : Finset (Fin 2 → ℕ) :=
  (reducedExponents q 2).filter fun p ↦
    j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p 0) (Fin.snoc y_mid (p 1)) ∈ T

/-- Two-coordinate radix compression of $T$ along coordinates `j.castSucc` and
`Fin.last (m₀ + 1)`. -/
def compress2D (q m₀ : ℕ) (j : Fin (m₀ + 1)) (T : Finset (Fin (m₀ + 2) → ℕ)) :
    Finset (Fin (m₀ + 2) → ℕ) :=
  (reducedExponents q m₀).biUnion fun y_mid ↦
    (radixDownset q 2 (#(slice2D q m₀ j T y_mid))).image fun p ↦
      j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p 0) (Fin.snoc y_mid (p 1))

theorem compressCoord_swap_mem {q m : ℕ} (i : Fin (m + 1))
    {T : Finset (Fin (m + 1) → ℕ)} (hfix : compressCoord q m i T = T)
    {c : ℕ} (hc : c < q) {w₁ w₂ : Fin m → ℕ}
    (hw₁ : i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c w₁ ∈ T)
    (hw₂_red : w₂ ∈ reducedExponents q m)
    (hle : radixVal q m w₂ ≤ radixVal q m w₁) :
    i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c w₂ ∈ T := by
  have hw₁' : i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c w₁ ∈ compressCoord q m i T := by
    rwa [hfix]
  simp only [compressCoord, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hw₁'
  rcases hw₁' with ⟨c', hc', w₁', hw₁'_rad, heq⟩
  have hc_eq : c' = c := by simpa using congrFun heq i
  rcases hc_eq with rfl
  have hw₁_eq : w₁' = w₁ := insertNth_injective i c' heq
  rcases hw₁_eq with rfl
  simp only [radixDownset, Finset.mem_filter] at hw₁'_rad
  have hw₂_mem : i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c' w₂ ∈ compressCoord q m i T := by
    simp only [compressCoord, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨c', hc, w₂, Finset.mem_filter.mpr ⟨hw₂_red, lt_of_le_of_lt hle hw₁'_rad.2⟩, rfl⟩
  rwa [hfix] at hw₂_mem

theorem compress2D_swap_mem {q m₀ : ℕ} (j : Fin (m₀ + 1))
    {T : Finset (Fin (m₀ + 2) → ℕ)} (hfix : compress2D q m₀ j T = T)
    {y_mid : Fin m₀ → ℕ} (hy_red : y_mid ∈ reducedExponents q m₀)
    {p₁ p₂ : Fin 2 → ℕ}
    (hp₁ : j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p₁ 0)
      (Fin.snoc y_mid (p₁ 1)) ∈ T)
    (hp₂_red : p₂ ∈ reducedExponents q 2)
    (hle : radixVal q 2 p₂ ≤ radixVal q 2 p₁) :
    j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p₂ 0)
      (Fin.snoc y_mid (p₂ 1)) ∈ T := by
  have hp₁' :
      j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p₁ 0) (Fin.snoc y_mid (p₁ 1)) ∈
        compress2D q m₀ j T := by
    rwa [hfix]
  simp only [compress2D, Finset.mem_biUnion, Finset.mem_image] at hp₁'
  rcases hp₁' with ⟨y', _, p', hp'_rad, heq⟩
  have h0 : p' 0 = p₁ 0 := by simpa using congrFun heq j.castSucc
  have hsnoc : Fin.snoc y' (p' 1) = Fin.snoc y_mid (p₁ 1) :=
    insertNth_injective j.castSucc (p' 0) (by simpa [h0] using heq)
  have hy_eq : y' = y_mid := by
    ext r
    have hr := congrFun hsnoc r.castSucc
    simpa using hr
  have h1 : p' 1 = p₁ 1 := by simpa using congrFun hsnoc (Fin.last m₀)
  have hp_eq : p' = p₁ := by ext i; fin_cases i <;> simp [h0, h1]
  rcases hy_eq with rfl
  rcases hp_eq with rfl
  simp only [radixDownset, Finset.mem_filter] at hp'_rad
  have hp₂_mem :
      j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p₂ 0) (Fin.snoc y' (p₂ 1)) ∈
        compress2D q m₀ j T := by
    simp only [compress2D, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨y', hy_red, p₂, Finset.mem_filter.mpr ⟨hp₂_red, lt_of_le_of_lt hle hp'_rad.2⟩, rfl⟩
  rwa [hfix] at hp₂_mem

theorem compressCoord_props (q : ℕ) (hq : 1 ≤ q) (m : ℕ)
    (ih : ∀ S : Finset (Fin m → ℕ), IsDownset q m S → ∀ W : ℕ,
      #(S.filter fun u ↦ W ≤ expWeight m u) ≤
        #((radixDownset q m (#S)).filter fun u ↦ W ≤ expWeight m u))
    (T : Finset (Fin (m + 1) → ℕ)) (hT : IsDownset q (m + 1) T) (W : ℕ)
    (i : Fin (m + 1)) :
    IsDownset q (m + 1) (compressCoord q m i T) ∧
    #(compressCoord q m i T) = #T ∧
    #(T.filter fun u ↦ W ≤ expWeight (m + 1) u) ≤
      #((compressCoord q m i T).filter fun u ↦ W ≤ expWeight (m + 1) u) ∧
    (compressCoord q m i T ≠ T →
      (∑ u ∈ compressCoord q m i T, radixVal q (m + 1) u) < ∑ u ∈ T, radixVal q (m + 1) u) := by
  let T₀ := compressCoord q m i T
  have hmem_T₀ : ∀ c u',
      i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c u' ∈ T₀ ↔
        c < q ∧ u' ∈ radixDownset q m (#(sliceCoord q m i T c)) := by
    intro c u'
    simp only [T₀, compressCoord, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨c', hc', w', hw', heq⟩
      have hc_eq : c' = c := by simpa using congrFun heq i
      subst c'
      exact ⟨hc', insertNth_injective i c heq ▸ hw'⟩
    · rintro ⟨hc, hu'⟩
      exact ⟨c, hc, u', hu', rfl⟩
  have hslice_le : ∀ c, #(sliceCoord q m i T c) ≤ q ^ m := fun c ↦
    card_le_pow_of_subset_reducedExponents (Finset.filter_subset _ _)
  have hT₀_down : IsDownset q (m + 1) T₀ := by
    refine ⟨?_, fun u hu v hle ↦ ?_⟩
    · intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨c, hc, hu_img⟩
      rcases Finset.mem_image.mp hu_img with ⟨u', hu', rfl⟩
      rw [Finset.mem_range] at hc
      simp only [radixDownset, Finset.mem_filter, mem_reducedExponents_iff] at hu' ⊢
      refine Fin.succAboveCases i (by simpa using hc) (fun j ↦ by simpa using hu'.1 j)
    · rcases Finset.mem_biUnion.mp hu with ⟨c, hc, hu_img⟩
      rcases Finset.mem_image.mp hu_img with ⟨u', hu', rfl⟩
      rw [Finset.mem_range] at hc
      rw [← eq_insertNth i v, hmem_T₀]
      have hvc : v i ≤ c := by simpa using hle i
      refine ⟨lt_of_le_of_lt hvc hc, ?_⟩
      have hanti := sliceCoord_card_anti i hT hvc
      have hu'_down := (isDownset_radixDownset q m (#(sliceCoord q m i T c))).2 u' hu'
        (fun j ↦ v (i.succAbove j)) (fun j ↦ by simpa using hle (i.succAbove j))
      simp only [radixDownset, Finset.mem_filter] at hu'_down ⊢
      exact ⟨hu'_down.1, lt_of_lt_of_le hu'_down.2 hanti⟩
  have hdisj_T : (Finset.range q : Set ℕ).PairwiseDisjoint fun c ↦
      (sliceCoord q m i T c).image (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨_, _, heq⟩
    have hi_eq := congrFun heq i
    simp at hi_eq
    exact hne hi_eq.symm
  have hunion_T : T = (Finset.range q).biUnion fun c ↦
      (sliceCoord q m i T c).image (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      sliceCoord, Finset.mem_filter]
    constructor
    · intro huT
      have hu_red := mem_reducedExponents_iff.mp (hT.1 huT)
      refine ⟨u i, hu_red i, fun j ↦ u (i.succAbove j),
        ⟨mem_reducedExponents_iff.mpr fun j ↦ hu_red (i.succAbove j),
          by rwa [eq_insertNth i u]⟩, eq_insertNth i u⟩
    · rintro ⟨c, _, u', ⟨_, huT⟩, rfl⟩
      exact huT
  have hdisj_T₀ : (Finset.range q : Set ℕ).PairwiseDisjoint fun c ↦
      (radixDownset q m (#(sliceCoord q m i T c))).image
        (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨_, _, heq⟩
    have hi_eq := congrFun heq i
    simp at hi_eq
    exact hne hi_eq.symm
  have hT₀_card : #T₀ = #T := by
    have h1 : #T = ∑ c ∈ Finset.range q, #(sliceCoord q m i T c) := by
      conv_lhs => rw [hunion_T]
      rw [Finset.card_biUnion hdisj_T]
      exact Finset.sum_congr rfl fun c _ ↦
        Finset.card_image_of_injective _ (insertNth_injective i c)
    have h2 : #T₀ = ∑ c ∈ Finset.range q, #(sliceCoord q m i T c) := by
      dsimp only [T₀, compressCoord]
      rw [Finset.card_biUnion hdisj_T₀]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.card_image_of_injective _ (insertNth_injective i c)]
      exact card_radixDownset (hslice_le c)
    omega
  have hT₀_wt : #(T.filter fun u ↦ W ≤ expWeight (m + 1) u) ≤
      #(T₀.filter fun u ↦ W ≤ expWeight (m + 1) u) := by
    have h1 : #(T.filter fun u ↦ W ≤ expWeight (m + 1) u) =
        ∑ c ∈ Finset.range q,
          #((sliceCoord q m i T c).filter fun u' ↦ W - c ≤ expWeight m u') := by
      have hfil : T.filter (fun u ↦ W ≤ expWeight (m + 1) u) =
          (Finset.range q).biUnion fun c ↦
            ((sliceCoord q m i T c).filter fun u' ↦ W - c ≤ expWeight m u').image
              (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image, sliceCoord]
        constructor
        · rintro ⟨huT, huW⟩
          have hu_red := mem_reducedExponents_iff.mp (hT.1 huT)
          refine ⟨u i, hu_red i, fun j ↦ u (i.succAbove j),
            ⟨⟨mem_reducedExponents_iff.mpr fun j ↦ hu_red (i.succAbove j), ?_⟩, ?_⟩,
            eq_insertNth i u⟩
          · rwa [eq_insertNth i u]
          · rw [← eq_insertNth i u, expWeight_insertNth] at huW
            omega
        · rintro ⟨c, _, u', ⟨⟨_, huT⟩, huW⟩, rfl⟩
          refine ⟨huT, ?_⟩
          rw [expWeight_insertNth]
          omega
      have hdisj_sub : (Finset.range q : Set ℕ).PairwiseDisjoint fun c ↦
          ((sliceCoord q m i T c).filter fun u' ↦ W - c ≤ expWeight m u').image
            (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) :=
        hdisj_T.mono fun c ↦ Finset.image_subset_image (Finset.filter_subset _ _)
      rw [hfil, Finset.card_biUnion hdisj_sub]
      exact Finset.sum_congr rfl fun c _ ↦
        Finset.card_image_of_injective _ (insertNth_injective i c)
    have h2 : #(T₀.filter fun u ↦ W ≤ expWeight (m + 1) u) =
        ∑ c ∈ Finset.range q,
          #((radixDownset q m (#(sliceCoord q m i T c))).filter fun u' ↦
            W - c ≤ expWeight m u') := by
      have hfil : T₀.filter (fun u ↦ W ≤ expWeight (m + 1) u) =
          (Finset.range q).biUnion fun c ↦
            ((radixDownset q m (#(sliceCoord q m i T c))).filter fun u' ↦
              W - c ≤ expWeight m u').image
              (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨huT₀, huW⟩
          have hu_mem := (hmem_T₀ (u i) (fun j ↦ u (i.succAbove j))).mp
            (by rwa [eq_insertNth i u])
          refine ⟨u i, hu_mem.1, fun j ↦ u (i.succAbove j), ⟨hu_mem.2, ?_⟩,
            eq_insertNth i u⟩
          rw [← eq_insertNth i u, expWeight_insertNth] at huW
          omega
        · rintro ⟨c, hc, u', ⟨hu', huW⟩, rfl⟩
          refine ⟨(hmem_T₀ c u').mpr ⟨hc, hu'⟩, ?_⟩
          rw [expWeight_insertNth]
          omega
      have hdisj_sub : (Finset.range q : Set ℕ).PairwiseDisjoint fun c ↦
          ((radixDownset q m (#(sliceCoord q m i T c))).filter fun u' ↦
            W - c ≤ expWeight m u').image
            (i.insertNth (α := fun _ : Fin (m + 1) ↦ ℕ) c) :=
        hdisj_T₀.mono fun c ↦ Finset.image_subset_image (Finset.filter_subset _ _)
      rw [hfil, Finset.card_biUnion hdisj_sub]
      exact Finset.sum_congr rfl fun c _ ↦
        Finset.card_image_of_injective _ (insertNth_injective i c)
    rw [h1, h2]
    exact Finset.sum_le_sum fun c _ ↦
      ih (sliceCoord q m i T c) (sliceCoord_isDownset i hT c) (W - c)
  have hT₀_phi_lt : T₀ ≠ T →
      (∑ u ∈ T₀, radixVal q (m + 1) u) < ∑ u ∈ T, radixVal q (m + 1) u := by
    intro hne_T₀
    let f : Fin m → ℕ := fun j ↦ (i.succAbove j).1
    have hf : StrictMono f := fun a b hab ↦ Fin.succAbove_lt_succAbove_iff.mpr hab
    have hsum_T : ∑ u ∈ T, radixVal q (m + 1) u =
        ∑ c ∈ Finset.range q,
          (c * q ^ i.1 * #(sliceCoord q m i T c) +
            ∑ u' ∈ sliceCoord q m i T c, powSum q f u') := by
      conv_lhs => rw [hunion_T]
      rw [Finset.sum_biUnion hdisj_T]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ insertNth_injective i c heq)]
      simp only [radixVal_insertNth, f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring_nf
    have hsum_T₀ : ∑ u ∈ T₀, radixVal q (m + 1) u =
        ∑ c ∈ Finset.range q,
          (c * q ^ i.1 * #(sliceCoord q m i T c) +
            ∑ u' ∈ radixDownset q m (#(sliceCoord q m i T c)), powSum q f u') := by
      dsimp only [T₀, compressCoord]
      rw [Finset.sum_biUnion hdisj_T₀]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ insertNth_injective i c heq)]
      simp only [radixVal_insertNth, f, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        card_radixDownset (hslice_le c)]
      ring_nf
    have hex_c : ∃ c ∈ Finset.range q,
        radixDownset q m (#(sliceCoord q m i T c)) ≠ sliceCoord q m i T c := by
      by_contra hno
      push Not at hno
      apply hne_T₀
      dsimp only [T₀, compressCoord]
      conv_rhs => rw [hunion_T]
      refine Finset.biUnion_congr rfl fun c hc ↦ ?_
      rw [hno c hc]
    rcases hex_c with ⟨c₀, hc₀, hslice_ne⟩
    have hstrict_c₀ := sum_powSum_radixDownset_lt_of_ne hq hf
      (Finset.filter_subset _ _ : sliceCoord q m i T c₀ ⊆ reducedExponents q m) hslice_ne
    rw [hsum_T, hsum_T₀]
    exact Finset.sum_lt_sum (fun c _ ↦ Nat.add_le_add_left
      (sum_powSum_radixDownset_le hq hf (Finset.filter_subset _ _)) _)
      ⟨c₀, hc₀, Nat.add_lt_add_left hstrict_c₀ _⟩
  exact ⟨hT₀_down, hT₀_card, hT₀_wt, hT₀_phi_lt⟩

theorem compress2D_props (q : ℕ) (hq : 1 ≤ q) (m₀ : ℕ) (j : Fin (m₀ + 1))
    (T' : Finset (Fin (m₀ + 2) → ℕ)) (hT' : IsDownset q (m₀ + 2) T') (W : ℕ) :
    IsDownset q (m₀ + 2) (compress2D q m₀ j T') ∧
    #(compress2D q m₀ j T') = #T' ∧
    #(T'.filter fun u ↦ W ≤ expWeight (m₀ + 2) u) ≤
      #((compress2D q m₀ j T').filter fun u ↦ W ≤ expWeight (m₀ + 2) u) ∧
    (compress2D q m₀ j T' ≠ T' →
      (∑ u ∈ compress2D q m₀ j T', radixVal q (m₀ + 2) u) <
        ∑ u ∈ T', radixVal q (m₀ + 2) u) := by
  let T₂ := compress2D q m₀ j T'
  let ins2 : (Fin 2 → ℕ) → (Fin m₀ → ℕ) → (Fin (m₀ + 2) → ℕ) := fun p y_mid ↦
    j.castSucc.insertNth (α := fun _ : Fin (m₀ + 2) ↦ ℕ) (p 0) (Fin.snoc y_mid (p 1))
  have hlast_sa : j.castSucc.succAbove (Fin.last m₀) = Fin.last (m₀ + 1) := by
    rw [Fin.succAbove_of_le_castSucc j.castSucc (Fin.last m₀)
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.is_le j))]
    rfl
  have hins2_last : ∀ p y_mid, ins2 p y_mid (Fin.last (m₀ + 1)) = p 1 := fun p y_mid ↦ by
    dsimp [ins2]
    rw [← hlast_sa, Fin.insertNth_apply_succAbove]
    simp
  have hins2_mid : ∀ p y_mid (r : Fin m₀),
      ins2 p y_mid (j.castSucc.succAbove r.castSucc) = y_mid r := fun p y_mid r ↦ by
    dsimp [ins2]
    rw [Fin.insertNth_apply_succAbove]
    simp
  have hins2_inj : ∀ y_mid, Function.Injective (fun p ↦ ins2 p y_mid) := by
    intro y_mid p₁ p₂ heq
    have h0 : p₁ 0 = p₂ 0 := by simpa [ins2] using congrFun heq j.castSucc
    have hsnoc : Fin.snoc y_mid (p₁ 1) = Fin.snoc y_mid (p₂ 1) :=
      insertNth_injective j.castSucc (p₁ 0) (by simpa [ins2, h0] using heq)
    have h1 : p₁ 1 = p₂ 1 := by simpa using congrFun hsnoc (Fin.last m₀)
    ext i; fin_cases i <;> simp [h0, h1]
  have hins2_eq : ∀ u : Fin (m₀ + 2) → ℕ,
      ins2 (fun i : Fin 2 ↦ if i = 0 then u j.castSucc else u (Fin.last (m₀ + 1)))
        (fun r : Fin m₀ ↦ u (j.castSucc.succAbove r.castSucc)) = u := by
    intro u
    have hsnoc : Fin.snoc (fun r : Fin m₀ ↦ u (j.castSucc.succAbove r.castSucc))
        (u (Fin.last (m₀ + 1))) = fun k : Fin (m₀ + 1) ↦ u (j.castSucc.succAbove k) := by
      ext k
      refine Fin.lastCases (by simp [hlast_sa]) (fun r ↦ by simp) k
    dsimp [ins2]
    simp only [hsnoc]
    exact eq_insertNth j.castSucc u
  have hins2_wt : ∀ p y_mid,
      expWeight (m₀ + 2) (ins2 p y_mid) = p 0 + p 1 + expWeight m₀ y_mid := by
    intro p y_mid
    dsimp [ins2]
    rw [expWeight_insertNth]
    simp [expWeight, Fin.sum_univ_castSucc]
    ring
  have hdisj2 : ∀ (Smap : (Fin m₀ → ℕ) → Finset (Fin 2 → ℕ)),
      (reducedExponents q m₀ : Set (Fin m₀ → ℕ)).PairwiseDisjoint fun y_mid ↦
        (Smap y_mid).image (fun p ↦ ins2 p y_mid) := by
    intro Smap y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨p₂, _, heq⟩
    have h0 : p₂ 0 = p₁ 0 := by simpa [ins2] using congrFun heq j.castSucc
    have hsnoc : Fin.snoc y₂ (p₂ 1) = Fin.snoc y₁ (p₁ 1) :=
      insertNth_injective j.castSucc (p₂ 0) (by simpa [ins2, h0] using heq)
    have hy : y₁ = y₂ := by
      ext r
      have hr := congrFun hsnoc r.castSucc
      simpa using hr.symm
    exact hne hy
  have hslice2_down : ∀ y_mid, IsDownset q 2 (slice2D q m₀ j T' y_mid) := by
    intro y_mid
    refine ⟨Finset.filter_subset _ _, fun p hp p' hle ↦ ?_⟩
    simp only [slice2D, Finset.mem_filter, mem_reducedExponents_iff] at hp ⊢
    refine ⟨fun i ↦ lt_of_le_of_lt (hle i) (hp.1 i), ?_⟩
    refine hT'.2 _ hp.2 _ fun k ↦ ?_
    refine Fin.succAboveCases j.castSucc (by simpa using hle 0) (fun r ↦ ?_) k
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
    · change ins2 p' y_mid (j.castSucc.succAbove (Fin.last m₀)) ≤
        ins2 p y_mid (j.castSucc.succAbove (Fin.last m₀))
      rw [hlast_sa, hins2_last, hins2_last]
      exact hle 1
    · change ins2 p' y_mid (j.castSucc.succAbove r₀.castSucc) ≤
        ins2 p y_mid (j.castSucc.succAbove r₀.castSucc)
      rw [hins2_mid, hins2_mid]
  have hmem_T₂ : ∀ p y_mid,
      ins2 p y_mid ∈ T₂ ↔
        y_mid ∈ reducedExponents q m₀ ∧
          p ∈ radixDownset q 2 (#(slice2D q m₀ j T' y_mid)) := by
    intro p y_mid
    simp only [T₂, compress2D, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨y', hy', p', hp', heq⟩
      have h0 : p' 0 = p 0 := by simpa [ins2] using congrFun heq j.castSucc
      have hsnoc : Fin.snoc y' (p' 1) = Fin.snoc y_mid (p 1) :=
        insertNth_injective j.castSucc (p' 0) (by simpa [ins2, h0] using heq)
      have hy_eq : y' = y_mid := by
        ext r; have hr := congrFun hsnoc r.castSucc; simpa using hr
      have h1 : p' 1 = p 1 := by simpa using congrFun hsnoc (Fin.last m₀)
      have hp_eq : p' = p := by ext i; fin_cases i <;> simp [h0, h1]
      subst hy_eq hp_eq
      exact ⟨hy', hp'⟩
    · rintro ⟨hy, hp⟩
      exact ⟨y_mid, hy, p, hp, rfl⟩
  have hslice2_le : ∀ y_mid, #(slice2D q m₀ j T' y_mid) ≤ q ^ 2 := fun y_mid ↦
    card_le_pow_of_subset_reducedExponents (Finset.filter_subset _ _)
  have hunion_T' : T' = (reducedExponents q m₀).biUnion fun y_mid ↦
      (slice2D q m₀ j T' y_mid).image (fun p ↦ ins2 p y_mid) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_image, slice2D, Finset.mem_filter]
    constructor
    · intro hu
      have hu_red := mem_reducedExponents_iff.mp (hT'.1 hu)
      let y' : Fin m₀ → ℕ := fun r ↦ u (j.castSucc.succAbove r.castSucc)
      let p' : Fin 2 → ℕ := fun i ↦ if i = 0 then u j.castSucc else u (Fin.last (m₀ + 1))
      refine ⟨y', mem_reducedExponents_iff.mpr fun r ↦ hu_red _, p', ?_, hins2_eq u⟩
      refine ⟨mem_reducedExponents_iff.mpr fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa [p'] using hu_red j.castSucc
        · simpa [p'] using hu_red (Fin.last (m₀ + 1))
      · change ins2 p' y' ∈ T'
        rwa [hins2_eq u]
    · rintro ⟨_, _, _, ⟨_, hu⟩, rfl⟩
      exact hu
  have hT₂_down : IsDownset q (m₀ + 2) T₂ := by
    refine ⟨?_, fun u hu v hle ↦ ?_⟩
    · intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨y_mid, hy, hu_img⟩
      rcases Finset.mem_image.mp hu_img with ⟨p, hp, rfl⟩
      rw [mem_reducedExponents_iff]
      refine Fin.succAboveCases j.castSucc (by
        simpa using (mem_reducedExponents_iff.mp
          ((radixDownset_subset q 2 _) hp)) 0)
        (fun r ↦ Fin.lastCases ?_ ?_ r)
      · change ins2 p y_mid (j.castSucc.succAbove (Fin.last m₀)) < q
        rw [hlast_sa, hins2_last]
        exact (mem_reducedExponents_iff.mp ((radixDownset_subset q 2 _) hp)) 1
      · intro r₀
        change ins2 p y_mid (j.castSucc.succAbove r₀.castSucc) < q
        rw [hins2_mid]
        exact mem_reducedExponents_iff.mp hy r₀
    · rcases Finset.mem_biUnion.mp hu with ⟨y_mid, hy, hu_img⟩
      rcases Finset.mem_image.mp hu_img with ⟨p, hp, rfl⟩
      let y_v : Fin m₀ → ℕ := fun r ↦ v (j.castSucc.succAbove r.castSucc)
      let p_v : Fin 2 → ℕ := fun i ↦ if i = 0 then v j.castSucc else v (Fin.last (m₀ + 1))
      have hv_rw : v = ins2 p_v y_v := (hins2_eq v).symm
      rw [hv_rw, hmem_T₂]
      have hy_v_le : ∀ r, y_v r ≤ y_mid r := fun r ↦ by
        have hle_r := hle (j.castSucc.succAbove r.castSucc)
        change v (j.castSucc.succAbove r.castSucc) ≤
          ins2 p y_mid (j.castSucc.succAbove r.castSucc) at hle_r
        rw [hins2_mid] at hle_r
        exact hle_r
      refine ⟨mem_reducedExponents_iff.mpr fun r ↦
        lt_of_le_of_lt (hy_v_le r) (mem_reducedExponents_iff.mp hy r), ?_⟩
      have hanti : #(slice2D q m₀ j T' y_mid) ≤ #(slice2D q m₀ j T' y_v) :=
        Finset.card_le_card fun q' hq' ↦ by
          simp only [slice2D, Finset.mem_filter] at hq' ⊢
          refine ⟨hq'.1, hT'.2 _ hq'.2 _ fun k ↦ ?_⟩
          refine Fin.succAboveCases j.castSucc (by simp)
            (Fin.lastCases ?_ ?_) k
          · change ins2 q' y_v (j.castSucc.succAbove (Fin.last m₀)) ≤
              ins2 q' y_mid (j.castSucc.succAbove (Fin.last m₀))
            rw [hlast_sa, hins2_last, hins2_last]
          · intro r
            change ins2 q' y_v (j.castSucc.succAbove r.castSucc) ≤
              ins2 q' y_mid (j.castSucc.succAbove r.castSucc)
            rw [hins2_mid, hins2_mid]
            exact hy_v_le r
      have hp_v_le : ∀ i, p_v i ≤ p i := fun i ↦ by
        fin_cases i
        · simpa [p_v] using hle j.castSucc
        · have hle_last := hle (Fin.last (m₀ + 1))
          change v (Fin.last (m₀ + 1)) ≤ ins2 p y_mid (Fin.last (m₀ + 1)) at hle_last
          rw [hins2_last] at hle_last
          simpa [p_v] using hle_last
      have hp_down := (isDownset_radixDownset q 2 (#(slice2D q m₀ j T' y_mid))).2 p hp
        p_v hp_v_le
      simp only [radixDownset, Finset.mem_filter] at hp_down ⊢
      exact ⟨hp_down.1, lt_of_lt_of_le hp_down.2 hanti⟩
  have hT₂_card : #T₂ = #T' := by
    have h1 : #T' = ∑ y_mid ∈ reducedExponents q m₀, #(slice2D q m₀ j T' y_mid) := by
      conv_lhs => rw [hunion_T']
      rw [Finset.card_biUnion (hdisj2 _)]
      exact Finset.sum_congr rfl fun y _ ↦
        Finset.card_image_of_injective _ (hins2_inj y)
    have h2 : #T₂ = ∑ y_mid ∈ reducedExponents q m₀, #(slice2D q m₀ j T' y_mid) := by
      dsimp [T₂, compress2D]
      rw [Finset.card_biUnion (hdisj2 _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_image_of_injective _ (hins2_inj y)]
      exact card_radixDownset (hslice2_le y)
    omega
  have hT₂_wt : #(T'.filter fun u ↦ W ≤ expWeight (m₀ + 2) u) ≤
      #(T₂.filter fun u ↦ W ≤ expWeight (m₀ + 2) u) := by
    have h1 : #(T'.filter fun u ↦ W ≤ expWeight (m₀ + 2) u) =
        ∑ y_mid ∈ reducedExponents q m₀,
          #((slice2D q m₀ j T' y_mid).filter fun p ↦ W - expWeight m₀ y_mid ≤ p 0 + p 1) := by
      have hfil : T'.filter (fun u ↦ W ≤ expWeight (m₀ + 2) u) =
          (reducedExponents q m₀).biUnion fun y_mid ↦
            ((slice2D q m₀ j T' y_mid).filter fun p ↦
              W - expWeight m₀ y_mid ≤ p 0 + p 1).image (fun p ↦ ins2 p y_mid) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hu, huW⟩
          have hmem : u ∈ (reducedExponents q m₀).biUnion fun y_mid ↦
              (slice2D q m₀ j T' y_mid).image (fun p ↦ ins2 p y_mid) := by
            rwa [← hunion_T']
          rcases Finset.mem_biUnion.mp hmem with ⟨y_mid, hy, hu_img⟩
          rcases Finset.mem_image.mp hu_img with ⟨p, hp, rfl⟩
          rw [hins2_wt] at huW
          exact ⟨y_mid, hy, p, ⟨hp, by omega⟩, rfl⟩
        · rintro ⟨y_mid, hy, p, ⟨hp, hpW⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [hunion_T']
            exact Finset.mem_biUnion.mpr ⟨y_mid, hy, Finset.mem_image_of_mem _ hp⟩
          · rw [hins2_wt]; omega
      have hdisj_sub : (reducedExponents q m₀ : Set (Fin m₀ → ℕ)).PairwiseDisjoint fun y_mid ↦
          ((slice2D q m₀ j T' y_mid).filter fun p ↦
            W - expWeight m₀ y_mid ≤ p 0 + p 1).image (fun p ↦ ins2 p y_mid) :=
        (hdisj2 _).mono fun y_mid ↦ Finset.image_subset_image (Finset.filter_subset _ _)
      rw [hfil, Finset.card_biUnion hdisj_sub]
      exact Finset.sum_congr rfl fun y _ ↦
        Finset.card_image_of_injective _ (hins2_inj y)
    have h2 : #(T₂.filter fun u ↦ W ≤ expWeight (m₀ + 2) u) =
        ∑ y_mid ∈ reducedExponents q m₀,
          #((radixDownset q 2 (#(slice2D q m₀ j T' y_mid))).filter fun p ↦
            W - expWeight m₀ y_mid ≤ p 0 + p 1) := by
      have hfil : T₂.filter (fun u ↦ W ≤ expWeight (m₀ + 2) u) =
          (reducedExponents q m₀).biUnion fun y_mid ↦
            ((radixDownset q 2 (#(slice2D q m₀ j T' y_mid))).filter fun p ↦
              W - expWeight m₀ y_mid ≤ p 0 + p 1).image (fun p ↦ ins2 p y_mid) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hu, huW⟩
          rcases Finset.mem_biUnion.mp hu with ⟨y_mid, hy, hu_img⟩
          rcases Finset.mem_image.mp hu_img with ⟨p, hp, rfl⟩
          rw [hins2_wt] at huW
          exact ⟨y_mid, hy, p, ⟨hp, by omega⟩, rfl⟩
        · rintro ⟨y_mid, hy, p, ⟨hp, hpW⟩, rfl⟩
          exact ⟨(hmem_T₂ p y_mid).mpr ⟨hy, hp⟩, by rw [hins2_wt]; omega⟩
      have hdisj_sub : (reducedExponents q m₀ : Set (Fin m₀ → ℕ)).PairwiseDisjoint fun y_mid ↦
          ((radixDownset q 2 (#(slice2D q m₀ j T' y_mid))).filter fun p ↦
            W - expWeight m₀ y_mid ≤ p 0 + p 1).image (fun p ↦ ins2 p y_mid) :=
        (hdisj2 _).mono fun y_mid ↦ Finset.image_subset_image (Finset.filter_subset _ _)
      rw [hfil, Finset.card_biUnion hdisj_sub]
      exact Finset.sum_congr rfl fun y _ ↦
        Finset.card_image_of_injective _ (hins2_inj y)
    rw [h1, h2]
    refine Finset.sum_le_sum fun y_mid _ ↦ ?_
    have h2d := twoDim_radix_weight_count_ge q (slice2D q m₀ j T' y_mid)
      (hslice2_down y_mid).1 (hslice2_down y_mid).2 (W - expWeight m₀ y_mid)
    have hrad2_eq : radixDownset q 2 (#(slice2D q m₀ j T' y_mid)) =
        (reducedExponents q 2).filter fun p ↦ p 1 * q + p 0 < #(slice2D q m₀ j T' y_mid) := by
      ext p
      simp only [mem_radixDownset_iff, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have hval : radixVal q 2 p = p 1 * q + p 0 := by
        rw [radixVal_eq_sum]
        simp [powSum, Fin.sum_univ_two]
        ring
      rw [hval]
    rwa [hrad2_eq]
  have hT₂_phi : compress2D q m₀ j T' ≠ T' →
      (∑ u ∈ compress2D q m₀ j T', radixVal q (m₀ + 2) u) <
        ∑ u ∈ T', radixVal q (m₀ + 2) u := by
    intro hne
    let f₂ : Fin 2 → ℕ := ![j.1, m₀ + 1]
    have hf₂ : StrictMono f₂ := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd hab (lt_irrefl _)
      · dsimp only [f₂]
        exact Fin.is_lt j
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
    let f_m : Fin m₀ → ℕ := fun r ↦ (j.castSucc.succAbove r.castSucc).1
    have hrad_ins2 : ∀ p y_mid,
        radixVal q (m₀ + 2) (ins2 p y_mid) = powSum q f₂ p + powSum q f_m y_mid := by
      intro p y_mid
      have hlast : j.castSucc.succAbove (Fin.last m₀) = Fin.last (m₀ + 1) := by
        rw [Fin.succAbove_of_le_castSucc j.castSucc (Fin.last m₀)
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.is_le j))]
        rfl
      dsimp [ins2]
      rw [radixVal_insertNth]
      have hsplit_pow :
          powSum q (fun r : Fin (m₀ + 1) ↦ (j.castSucc.succAbove r).1)
            (Fin.snoc y_mid (p 1)) =
          p 1 * q ^ (m₀ + 1) + powSum q f_m y_mid := by
        simp [powSum, Fin.sum_univ_castSucc, hlast, f_m]
        ring
      rw [hsplit_pow]
      simp [powSum, Fin.sum_univ_two, f₂]
      ring
    have hex_y : ∃ y_mid ∈ reducedExponents q m₀,
        radixDownset q 2 (#(slice2D q m₀ j T' y_mid)) ≠ slice2D q m₀ j T' y_mid := by
      by_contra hno; push Not at hno
      apply hne
      conv_rhs => rw [hunion_T']
      exact Finset.biUnion_congr rfl fun y hy ↦ by rw [hno y hy]
    rcases hex_y with ⟨y₀, hy₀, hslice_ne⟩
    have hsum_T' : ∑ u ∈ T', radixVal q (m₀ + 2) u =
        ∑ y ∈ reducedExponents q m₀,
          ((∑ p ∈ slice2D q m₀ j T' y, powSum q f₂ p) +
            #(slice2D q m₀ j T' y) * powSum q f_m y) := by
      conv_lhs => rw [hunion_T']
      rw [Finset.sum_biUnion (hdisj2 _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hins2_inj y h)]
      simp [hrad_ins2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_T₂ : ∑ u ∈ T₂, radixVal q (m₀ + 2) u =
        ∑ y ∈ reducedExponents q m₀,
          ((∑ p ∈ radixDownset q 2 (#(slice2D q m₀ j T' y)), powSum q f₂ p) +
            #(slice2D q m₀ j T' y) * powSum q f_m y) := by
      dsimp [T₂, compress2D]
      rw [Finset.sum_biUnion (hdisj2 _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hins2_inj y h)]
      simp [hrad_ins2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        card_radixDownset (hslice2_le y)]
    have hstrict := sum_powSum_radixDownset_lt_of_ne hq hf₂ (hslice2_down y₀).1 hslice_ne
    change ∑ u ∈ T₂, radixVal q (m₀ + 2) u < ∑ u ∈ T', radixVal q (m₀ + 2) u
    rw [hsum_T', hsum_T₂]
    exact Finset.sum_lt_sum (fun y _ ↦ Nat.add_le_add_right
      (sum_powSum_radixDownset_le hq hf₂ (hslice2_down y).1) _)
      ⟨y₀, hy₀, Nat.add_lt_add_right hstrict _⟩
  exact ⟨hT₂_down, hT₂_card, hT₂_wt, hT₂_phi⟩

end RadixCompressionHelpers

end Papers.arxiv_2305_05157
