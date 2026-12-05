module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu Liu and Chaoping Xing, "Nonlinear codes with low redundancy",
arXiv:2310.14219 (v1, 2023), https://arxiv.org/abs/2310.14219.
Original paper copyright (c) 2023 Shu Liu and Chaoping Xing, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
public import PaperLib.InformationTheory.Coding.MDSDefect

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Section 2.3: Singleton Bound, Defect, Extended RS Codes, and Bose–Bush Bounds

This module formalizes Section 2.3 ("Defect", lines 300–334) of Shu Liu and Chaoping Xing,
*"Nonlinear codes with low redundancy"* (`arXiv:2310.14219v1`), together with the exact linear
redundancy formula $r_q^L(n, 3) = r$ for block lengths between consecutive projective Hamming
lengths:

1. The linear Singleton bound `\label{eq:x1}` (`singleton_bound_linear`), MDS and defect-$r$
   characterizations `\label{eq:x2}` (`isMDS_iff_finrank_eq`, `singletonDefect_iff_finrank_eq`).
2. Defect-$0$ maximum length bounds (line 323):
   * Unconditional finiteness `bddAbove_hasDefectLinearCode` for `3 ≤ d` via the Bose–Bush
     projective parity-check bound.
   * Extended Reed–Solomon realization `hasDefectLinearCode_card_add_one_zero` via
     `TauCeti.extendedReedSolomonCode`, proving $N_q(d, 0) \ge q + 1$
     (`card_add_one_le_maxDefectCodeLength_zero`).
   * Conditional upper bound $N_q(d, 0) \le q + 2$ under `TauCeti.MainMDSConjectureFor F`
     (`maxDefectCodeLength_zero_le_card_add_two`).
3. Lemma 2.1 (`\label{lem:2.1}`, line 326): $N_q(3, 0) = q + 1$ and $N_q(3, 1) = q^2 + q + 1$
   (`lemma_2_1`).
4. Exact distance-$3$ linear dimension and redundancy (`maxLinearCodeDim_three_eq_sub`,
   `minLinearRedundancy_three_eq`) via shortened projective Hamming parity-check matrices.

## Main declarations

* `Papers.arxiv_2310_14219.singleton_bound_linear`,
  `Papers.arxiv_2310_14219.isMDS_iff_finrank_eq`,
  `Papers.arxiv_2310_14219.singletonDefect_iff_finrank_eq`.
* `Papers.arxiv_2310_14219.hasDefectLinearCode_card_zero`,
  `Papers.arxiv_2310_14219.hasDefectLinearCode_card_add_one_zero`,
  `Papers.arxiv_2310_14219.bddAbove_hasDefectLinearCode`,
  `Papers.arxiv_2310_14219.card_add_one_le_maxDefectCodeLength_zero`,
  `Papers.arxiv_2310_14219.le_card_add_two_of_hasDefectLinearCode_zero`,
  `Papers.arxiv_2310_14219.maxDefectCodeLength_zero_le_card_add_two`.
* `Papers.arxiv_2310_14219.lemma_2_1`.
* `Papers.arxiv_2310_14219.maxLinearCodeDim_three_eq_sub`,
  `Papers.arxiv_2310_14219.minLinearRedundancy_three_eq`.

## Source correspondence

* `main.tex` (`arXiv:2310.14219v1`, Section 2.3, lines 300–334):
  * `\label{eq:x1}` (line 302): `singleton_bound_linear`, `isMDS_iff_finrank_eq`.
  * `\label{eq:x2}` (line 317): `singletonDefect_iff_finrank_eq`.
  * Line 323 ($N_q(d, 0) \ge q + 1$ via extended RS codes; $N_q(d, 0) \le q + 2$ under the Main
    Conjecture on MDS codes): `hasDefectLinearCode_card_add_one_zero`,
    `card_add_one_le_maxDefectCodeLength_zero`, `maxDefectCodeLength_zero_le_card_add_two`.
  * Lemma 2.1 (`\label{lem:2.1}`, line 326): `lemma_2_1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14219

open Finset TauCeti

/-! ### 1. Singleton bound, defect, extended RS lower bound, and conditional MDS upper bound -/

section SingletonDefectAndMDS

/-- **Singleton bound for linear codes** (`\label{eq:x1}`, line 302): every nonzero linear code
`C : LinearCode F (Fin n)` satisfies
`Module.finrank F C ≤ n - (C : Set (Fin n → F)).hammingMinDist + 1`. -/
theorem singleton_bound_linear {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ n - (C : Set (Fin n → F)).hammingMinDist + 1 := by
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  have hd_le := Set.hammingMinDist_le_card (C := (C : Set (Fin n → F)))
  rw [Fintype.card_fin] at hsing hd_le
  omega

/-- A nonzero linear code `C : LinearCode F (Fin n)` is Maximum Distance Separable (`TauCeti.IsMDS`)
if and only if equality holds in `\label{eq:x1}`:
`Module.finrank F C = n - (C : Set (Fin n → F)).hammingMinDist + 1`. -/
theorem isMDS_iff_finrank_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    TauCeti.IsMDS C ↔ Module.finrank F C = n - (C : Set (Fin n → F)).hammingMinDist + 1 := by
  rw [TauCeti.isMDS_iff_of_ne_bot hC, Fintype.card_fin]
  have hd_le := Set.hammingMinDist_le_card (C := (C : Set (Fin n → F)))
  rw [Fintype.card_fin] at hd_le
  omega

/-- A nonzero linear code `C : LinearCode F (Fin n)` has Singleton defect `r`
(`r ≤ n - d + 1`, line 317) if and only if
`Module.finrank F C = n - (C : Set (Fin n → F)).hammingMinDist + 1 - r`. -/
theorem singletonDefect_iff_finrank_eq {F : Type*} [Field F] [DecidableEq F] {n r : ℕ}
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥)
    (hr : r ≤ n - (C : Set (Fin n → F)).hammingMinDist + 1) :
    TauCeti.singletonDefect C = r ↔
      Module.finrank F C = n - (C : Set (Fin n → F)).hammingMinDist + 1 - r := by
  have hsum := TauCeti.finrank_add_hammingMinDist_add_singletonDefect hC
  have hd_le := Set.hammingMinDist_le_card (C := (C : Set (Fin n → F)))
  rw [Fintype.card_fin] at hsum hd_le
  omega

/-- For `2 ≤ d ≤ |F|`, full-length Reed–Solomon evaluation codes over `F` realize a defect-`0`
(MDS) linear code of block length `|F|` and minimum distance `d` (Section 2.3, line 323). -/
theorem hasDefectLinearCode_card_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd2 : 2 ≤ d) (hdq : d ≤ Fintype.card F) :
    TauCeti.HasDefectLinearCode F (Fintype.card F) d 0 := by
  let q := Fintype.card F
  let k := q - d + 1
  have hk1 : 1 ≤ k := by omega
  have hkq : k ≤ Fintype.card (Fin q) := by rw [Fintype.card_fin]; omega
  let α : Fin q → F := (Fintype.equivFin F).symm
  have hα : Function.Injective α := Equiv.injective _
  have hne : TauCeti.grsCode α 1 k ≠ ⊥ := TauCeti.grsCode_ne_bot hα 1 hk1 hkq
  have hd_eq : (TauCeti.grsCode α 1 k : Set (Fin q → F)).hammingMinDist = d := by
    rw [TauCeti.hammingMinDist_grsCode hα 1 hk1 hkq, Fintype.card_fin]
    omega
  have hMDS : TauCeti.IsMDS (TauCeti.grsCode α 1 k) := TauCeti.isMDS_grsCode hα 1 hk1 hkq
  exact ⟨TauCeti.grsCode α 1 k, hne, hd_eq,
    (TauCeti.singletonDefect_eq_zero_iff_isMDS hne).mpr hMDS⟩

/-- For `2 ≤ d ≤ |F| + 1`, singly-extended Reed–Solomon codes (`TauCeti.extendedReedSolomonCode`)
realize a defect-`0` (MDS) linear code of block length `|F| + 1` and minimum distance `d`
(Section 2.3, line 323). -/
theorem hasDefectLinearCode_card_add_one_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd2 : 2 ≤ d) (hdq : d ≤ Fintype.card F + 1) :
    TauCeti.HasDefectLinearCode F (Fintype.card F + 1) d 0 := by
  let q := Fintype.card F
  let k := q + 2 - d
  have hk1 : 1 ≤ k := by omega
  have hkq : k ≤ Fintype.card F + 1 := by omega
  let Cext : LinearCode F (Option F) := TauCeti.extendedReedSolomonCode (id : F → F) k
  have hCext_ne : Cext ≠ ⊥ := by
    dsimp [Cext]
    rw [TauCeti.extendedReedSolomonCode_def]
    exact TauCeti.extendedGRSCode_ne_bot Function.injective_id 1 hk1 hkq
  have hMDS_ext : TauCeti.IsMDS Cext :=
    TauCeti.isMDS_extendedReedSolomonCode Function.injective_id hk1 hkq
  have hdim_ext : Module.finrank F Cext = k :=
    TauCeti.finrank_extendedReedSolomonCode Function.injective_id hkq
  have hsum_ext := (TauCeti.isMDS_iff_of_ne_bot hCext_ne).mp hMDS_ext
  rw [hdim_ext, Fintype.card_option] at hsum_ext
  have hd_ext : (Cext : Set (Option F → F)).hammingMinDist = d := by omega
  have hcard_opt : Fintype.card (Option F) = q + 1 := Fintype.card_option
  let e : Fin (q + 1) ≃ Option F := (Fintype.equivFinOfCardEq hcard_opt).symm
  let C : LinearCode F (Fin (q + 1)) := TauCeti.reindex Cext e
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have h1 : TauCeti.reindex C e.symm = ⊥ := by rw [hbot, TauCeti.reindex_bot]
    rw [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl] at h1
    exact hCext_ne h1
  have hdim_C : Module.finrank F C = k := by
    rw [TauCeti.finrank_reindex]
    exact hdim_ext
  have hd_C : (C : Set (Fin (q + 1) → F)).hammingMinDist = d := by
    rw [TauCeti.hammingMinDist_reindex]
    exact hd_ext
  refine ⟨C, hC_ne, hd_C, ?_⟩
  rw [TauCeti.singletonDefect_of_ne_bot hC_ne, Fintype.card_fin, hdim_C, hd_C]
  omega

/-- For `3 ≤ d`, the set of block lengths admitting a nonzero linear code over `F` of minimum
distance `d` and Singleton defect `r` is bounded above by `∑ i < d - 1 + r, |F| ^ i` via the
Bose–Bush projective parity-check bound. -/
theorem bddAbove_hasDefectLinearCode (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {d : ℕ} (hd3 : 3 ≤ d) (r : ℕ) :
    BddAbove {n : ℕ | TauCeti.HasDefectLinearCode F n d r} := by
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨∑ i ∈ Finset.range (d - 1 + r), Fintype.card F ^ i, ?_⟩
  rintro n ⟨C, hC, hd_eq, hr_eq⟩
  have hsum := TauCeti.finrank_add_hammingMinDist_add_singletonDefect hC
  rw [Fintype.card_fin, hd_eq, hr_eq] at hsum
  have hcodim : n - Module.finrank F C = d - 1 + r := by omega
  have hbb := TauCeti.card_le_geom_sum_codim_of_three_le_hammingMinDist hC (by omega)
  rwa [Fintype.card_fin, hcodim] at hbb

/-- **Extended Reed–Solomon lower bound on $N_q(d, 0)$** (Section 2.3, line 323): for every finite
field `F` and distance `3 ≤ d ≤ |F| + 1`, $N_{|F|}(d, 0) \ge |F| + 1$. -/
theorem card_add_one_le_maxDefectCodeLength_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd3 : 3 ≤ d) (hdq : d ≤ Fintype.card F + 1) :
    Fintype.card F + 1 ≤ TauCeti.maxDefectCodeLength F d 0 := by
  rw [TauCeti.maxDefectCodeLength_def]
  exact le_csSup (bddAbove_hasDefectLinearCode F hd3 0)
    (hasDefectLinearCode_card_add_one_zero (by omega) hdq)

/-- Under `TauCeti.MainMDSConjectureFor F`, every block length `n` admitting a defect-`0` (MDS)
linear code of minimum distance `d` with `3 ≤ d ≤ n - 1` satisfies `n ≤ |F| + 2` (Section 2.3,
line 323). -/
theorem le_card_add_two_of_hasDefectLinearCode_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : TauCeti.MainMDSConjectureFor F) {n d : ℕ} (hd3 : 3 ≤ d) (hdn : d ≤ n - 1)
    (hdef : TauCeti.HasDefectLinearCode F n d 0) :
    n ≤ Fintype.card F + 2 := by
  obtain ⟨C, hC_ne, hd_eq, hs0⟩ := hdef
  have hMDS : TauCeti.IsMDS C := (TauCeti.singletonDefect_eq_zero_iff_isMDS hC_ne).mp hs0
  have hsum := TauCeti.finrank_add_hammingMinDist_add_singletonDefect hC_ne
  rw [Fintype.card_fin, hd_eq, hs0] at hsum
  exact h.length_le_card_add_two hMDS (by omega) (by omega)

/-- **Conditional Main MDS Conjecture upper bound on $N_q(d, 0)$** (Section 2.3, line 323): under
`TauCeti.MainMDSConjectureFor F`, for every distance `3 ≤ d ≤ |F| + 2`,
$N_{|F|}(d, 0) \le |F| + 2$. -/
theorem maxDefectCodeLength_zero_le_card_add_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : TauCeti.MainMDSConjectureFor F) {d : ℕ} (hd3 : 3 ≤ d) (hdq : d ≤ Fintype.card F + 2) :
    TauCeti.maxDefectCodeLength F d 0 ≤ Fintype.card F + 2 := by
  rw [TauCeti.maxDefectCodeLength_def]
  by_cases hne : {n : ℕ | TauCeti.HasDefectLinearCode F n d 0}.Nonempty
  · refine csSup_le hne fun n hn ↦ ?_
    by_cases hdn : d ≤ n - 1
    · exact le_card_add_two_of_hasDefectLinearCode_zero h hd3 hdn hn
    · obtain ⟨C, hC_ne, hd_eq, hs0⟩ := hn
      have hsum := TauCeti.finrank_add_hammingMinDist_add_singletonDefect hC_ne
      rw [Fintype.card_fin, hd_eq, hs0] at hsum
      omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- **Bose–Bush Defect-Length Identities** (`\label{lem:2.1}`, line 326): for every finite field `F`
of cardinality $q = |F|$, the maximum block lengths of MDS ($r = 0$) and Almost MDS ($r = 1$)
linear codes of minimum distance $3$ are $N_q(3, 0) = q + 1$ and $N_q(3, 1) = q^2 + q + 1$. -/
theorem lemma_2_1 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    TauCeti.maxDefectCodeLength F 3 0 = Fintype.card F + 1 ∧
      TauCeti.maxDefectCodeLength F 3 1 = Fintype.card F ^ 2 + Fintype.card F + 1 :=
  ⟨TauCeti.maxDefectCodeLength_three_zero F, TauCeti.maxDefectCodeLength_three_one F⟩

end SingletonDefectAndMDS

/-! ### 2. Exact distance-3 linear dimension and redundancy between Hamming lengths -/

section DistanceThreeLinearRedundancy

private lemma geom_sum_ge_len (q m : ℕ) (hq : 1 ≤ q) :
    m ≤ ∑ i ∈ Finset.range m, q ^ i := by
  calc m = ∑ _i ∈ Finset.range m, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range m, q ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q hq

private lemma geom_sum_mono (q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range a, q ^ i ≤ ∑ i ∈ Finset.range b, q ^ i :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma exists_linearCode_three_finrank_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hhi : n ≤ ∑ i ∈ Finset.range r, Fintype.card F ^ i) :
    ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) ∧ n - r ≤ Module.finrank F C := by
  let V := Fin r → F
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  have hcard_PV :
      Fintype.card (Projectivization F V) = ∑ i ∈ Finset.range r, Fintype.card F ^ i := by
    rw [Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank F V (Module.finrank_fin_fun (R := F)),
      Nat.card_eq_fintype_card]
  let e : Fin (∑ i ∈ Finset.range r, Fintype.card F ^ i) ≃ Projectivization F V :=
    (Fintype.equivFinOfCardEq hcard_PV).symm
  let f : Fin n → Projectivization F V := fun j ↦ e (Fin.castLE hhi j)
  have hf : Function.Injective f :=
    e.injective.comp (Fin.castLE_injective hhi)
  let L : (Fin n → F) →ₗ[F] V :=
    { toFun := fun x ↦ ∑ j : Fin n, x j • (f j).rep
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum] }
  let C : LinearCode F (Fin n) := LinearMap.ker L
  refine ⟨C, ?_, ?_⟩
  · intro x hx y hy hxy
    let z : Fin n → F := x - y
    have hz_mem : z ∈ C := C.sub_mem hx hy
    have hz_ker : ∑ j : Fin n, z j • (f j).rep = 0 := LinearMap.mem_ker.mp hz_mem
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hxy
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ z j ≠ 0
    have hdist_eq : hammingDist x y = S.card := by
      change (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j).card = S.card
      congr 1
      ext j
      simp [S, z, sub_ne_zero]
    have hsum_S : ∑ j ∈ S, z j • (f j).rep = 0 := by
      rw [← hz_ker]
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hj, zero_smul]
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hz_ne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
    rw [hdist_eq]
    by_contra hlt
    have hcases : S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
      have hj₀_mem : j₀ ∈ S := hj₀ ▸ Finset.mem_singleton_self j₀
      have hz0 : z j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      rw [hj₀, Finset.sum_singleton] at hsum_S
      exact (Projectivization.rep_ne_zero (f j₀)) ((smul_eq_zero.mp hsum_S).resolve_left hz0)
    · obtain ⟨j₁, j₂, hne12, hS12⟩ := Finset.card_eq_two.mp h2
      have hj₁_mem : j₁ ∈ S := hS12 ▸ Finset.mem_insert_self j₁ {j₂}
      have hj₂_mem : j₂ ∈ S := hS12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
      have hz1 : z j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
      have hz2 : z j₂ ≠ 0 := (Finset.mem_filter.mp hj₂_mem).2
      rw [hS12, Finset.sum_pair hne12] at hsum_S
      have hrel : (-(z j₁)⁻¹ * z j₂) • (f j₂).rep = (f j₁).rep := by
        have h1 : z j₁ • (f j₁).rep = (-z j₂) • (f j₂).rep := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hsum_S
        symm
        calc (f j₁).rep = (z j₁)⁻¹ • (z j₁ • (f j₁).rep) := by rw [inv_smul_smul₀ hz1]
          _ = (z j₁)⁻¹ • ((-z j₂) • (f j₂).rep) := by rw [h1]
          _ = (-(z j₁)⁻¹ * z j₂) • (f j₂).rep := by rw [smul_smul]; ring_nf
      have heq_f : f j₁ = f j₂ := by
        rw [← Projectivization.mk_rep (f j₁), ← Projectivization.mk_rep (f j₂),
          Projectivization.mk_eq_mk_iff']
        exact ⟨-(z j₁)⁻¹ * z j₂, hrel⟩
      exact hne12 (hf heq_f)
  · have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
    have hrg : Module.finrank F (LinearMap.range L) ≤ r := by
      simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range L)
    rw [hdom] at hrk
    change n - r ≤ Module.finrank F (LinearMap.ker L)
    omega

/-- **Exact maximum dimension of distance-$3$ linear codes**: for every finite field `F`, integer
`2 ≤ r`, and block length `n` in the interval
$\sum_{i=0}^{r-2} |F|^i < n \le \sum_{i=0}^{r-1} |F|^i$, the maximum dimension of a distance-$3$
linear code over `F` is $k_{|F|}(n, 3) = n - r$. -/
theorem maxLinearCodeDim_three_eq_sub {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (hr : 2 ≤ r)
    (hlo : ∑ i ∈ Finset.range (r - 1), Fintype.card F ^ i < n)
    (hhi : n ≤ ∑ i ∈ Finset.range r, Fintype.card F ^ i) :
    TauCeti.maxLinearCodeDim F n 3 = n - r := by
  classical
  have hr_le_n : r ≤ n := by
    have hge := geom_sum_ge_len (Fintype.card F) (r - 1) Fintype.card_pos
    omega
  apply le_antisymm
  · refine TauCeti.maxLinearCodeDim_le_iff.mpr fun C hC ↦ ?_
    by_cases hbot : C = ⊥
    · subst hbot; simp
    · have hne_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
      obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne_add
      have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨0, C.zero_mem, x, hx, hx0.symm⟩
      have hd : 3 ≤ (C : Set (Fin n → F)).hammingMinDist := (Set.le_hammingMinDist_iff hnt).mpr hC
      have hbb := TauCeti.card_le_geom_sum_codim_of_three_le_hammingMinDist hbot hd
      rw [Fintype.card_fin] at hbb
      by_contra hgt
      have hcodim : n - Module.finrank F C ≤ r - 1 := by omega
      have hsum_le := geom_sum_mono (Fintype.card F) hcodim
      omega
  · obtain ⟨C, hC, hdim⟩ := exists_linearCode_three_finrank_ge (F := F) hhi
    exact hdim.trans (TauCeti.finrank_le_maxLinearCodeDim hC)

/-- **Exact minimal linear redundancy for distance $3$**: for every finite field `F`, integer
`2 ≤ r`, and block length `n` in $\sum_{i=0}^{r-2} |F|^i < n \le \sum_{i=0}^{r-1} |F|^i$,
$r_{|F|}^L(n, 3) = r$. -/
theorem minLinearRedundancy_three_eq {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (hr : 2 ≤ r)
    (hlo : ∑ i ∈ Finset.range (r - 1), Fintype.card F ^ i < n)
    (hhi : n ≤ ∑ i ∈ Finset.range r, Fintype.card F ^ i) :
    TauCeti.minLinearRedundancy F n 3 = (r : ℝ) := by
  have hr_le_n : r ≤ n := by
    have hge := geom_sum_ge_len (Fintype.card F) (r - 1) Fintype.card_pos
    omega
  rw [TauCeti.minLinearRedundancy_eq_sub_maxLinearCodeDim,
    maxLinearCodeDim_three_eq_sub hr hlo hhi, Nat.cast_sub hr_le_n]
  ring

end DistanceThreeLinearRedundancy

end Papers.arxiv_2310_14219
