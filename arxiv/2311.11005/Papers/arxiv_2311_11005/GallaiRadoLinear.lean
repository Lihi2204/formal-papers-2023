module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueliang Li, Yuan Si, "Rainbow and
   Gallai-Rado numbers involving binary function equations", arXiv:2311.11005,
   https://arxiv.org/abs/2311.11005. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11005.RadoDefs
public import Papers.arxiv_2311_11005.ColoredStructure
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Linear Gallai--Rado Numbers and Repairs

This module formalizes the linear Rado and Gallai--Rado results in Section 4 of Xueliang Li and
Yuan Si, *Rainbow and Gallai--Rado numbers involving binary function equations* (`arXiv:2311.11005`,
`main.tex`, lines 324--416), together with the formal repair and
refutations for the multivariate linear theorem `GR_b(y = x + b : y = ∑ a_i x_i + c)`.

## Main declarations

- `Papers.arxiv_2311_11005.not_isKRegular_of_le`, `not_hasRadoNumber_of_not_isKRegular`,
  `not_isKRegular_two_linearBinEq`, `not_hasRadoNumber_linearBinEq`: nonexistence of `R_k(y=ax+b)`.
- `Papers.arxiv_2311_11005.gallaiRadoNumber_id_eq_radoNumber`,
  `gallaiRadoNumber_shiftEq_of_ge`: identity reduction and large-`k` shift theorem.
- `Papers.arxiv_2311_11005.validLinearRes`, `minValidLinearRes`,
  `not_hasGallaiRadoNumber_shiftEq_linearSumEq`, `gallaiRadoNumber_shiftEq_linearSumEq`,
  `gallaiRadoNumber_shiftEq_linearSumDistinctEq`, `refute_linearSumEq_formula_schur`,
  `refute_linearSumEq_formula_id`, `gallaiRadoNumber_linearSumEq_lt_paper_formula`:
  Section 4 multivariate linear theorem, distinct-antitone recovery, and refutations.

## Source correspondence

- `\label{Lem 1}` (`lines 327--332`): `not_isKRegular_of_le`, `not_hasRadoNumber_of_not_isKRegular`.
- Theorem (`lines 334--344`): `not_isKRegular_two_linearBinEq`, `not_hasRadoNumber_linearBinEq`.
- Theorem (`lines 347--352`): `hasGallaiRadoNumber_id_iff_hasRadoNumber`,
  `gallaiRadoNumber_id_eq_radoNumber`.
- Theorem (`lines 355--360`): `gallaiRadoNumber_shiftEq_of_ge`.
- Theorem (`lines 364--416`): `validLinearRes`, `minValidLinearRes`,
  `not_hasGallaiRadoNumber_shiftEq_linearSumEq`, `gallaiRadoNumber_shiftEq_linearSumEq`,
  `gallaiRadoNumber_shiftEq_linearSumDistinctEq`, and the literal refutations.

## Formalization Notes

In `lines 364--416`, the paper asserts
`GR_b(y = x + b : y = ∑_{i=1}^t a_i x_i + c) = ∑_{i=1}^t (λ_min + (i - 1)b) a_i + c`.
This stated value fails in general because `linearSumEq` allows repeated inputs
`x_1 = ... = x_t = λ_min` (yielding `max b (λ_min * ∑ a_i + c)`), and `t = 1, a_1 = 1, c = 0`
yields `b` rather than `1`. The paper's formula holds under `linearSumDistinctEq` with
`Antitone a` and `(2 ≤ t ∨ a 0 ≠ 1 ∨ c ≠ 0)`.
-/

public section

namespace Papers.arxiv_2311_11005

/-! ### 1. Non-regularity inheritance and nonexistence of `R_k(y = ax + b)` -/

section NonexistenceLinearBin

/-- Inheritance of non-regularity: if `1 ≤ r ≤ k` and `E` is not `r`-regular, then `E` is not
`k`-regular. -/
theorem not_isKRegular_of_le {t : ℕ} {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {E : (Fin t → ℕ+) → Prop} (hno : ¬ IsKRegular r E) : ¬ IsKRegular k E := by
  rw [isKRegular_iff] at hno ⊢
  push Not at hno ⊢
  rcases hno with ⟨χ, hnoχ⟩
  obtain ⟨χ', _, hχ'_rel⟩ := exists_refine_exact_coloring_pnat (fun z ↦ Fin.castLE hrk (χ z))
  refine ⟨χ', fun hmono ↦ hnoχ ?_⟩
  rcases hasMonoSolInf_iff.mp hmono with ⟨x, hx, c', hc'⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hasMonoSolInf_iff.mpr ⟨x, hx, ⟨0, hr⟩, fun i ↦ Fin.elim0 i⟩
  · refine hasMonoSolInf_iff.mpr ⟨x, hx, χ (x ⟨0, ht⟩), fun i ↦ ?_⟩
    rcases hχ'_rel (x i) (x ⟨0, ht⟩) ((hc' i).trans (hc' ⟨0, ht⟩).symm) with heq | hceq
    · rw [heq]
    · exact Fin.castLE_injective hrk hceq

/-- If `1 ≤ r ≤ k` and `E` is not `r`-regular, then the `k`-Rado number `R_k(E)` does not exist. -/
theorem not_hasRadoNumber_of_not_isKRegular {t : ℕ} {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {E : (Fin t → ℕ+) → Prop} (hno : ¬ IsKRegular r E) : ¬ HasRadoNumber k E := by
  have hnok := not_isKRegular_of_le hr hrk hno
  rw [isKRegular_iff] at hnok
  push Not at hnok
  rcases hnok with ⟨χ, hnoχ⟩
  exact not_hasRadoNumber_of_not_hasMonoSolInf χ hnoχ

private def linearBinEndpoint (a : ℕ+) (b : ℕ) (i : ℕ) : ℕ+ :=
  (linearBinFun a b)^[i - 1] 1

private lemma linearBinEndpoint_succ {a : ℕ+} {b i : ℕ} (hi : 1 ≤ i) :
    linearBinEndpoint a b (i + 1) = linearBinFun a b (linearBinEndpoint a b i) := by
  dsimp only [linearBinEndpoint]
  rw [Nat.add_sub_cancel]
  conv_lhs => rw [← Nat.sub_add_cancel hi]
  rw [Function.iterate_succ_apply']

private lemma linearBinEndpoint_lt_succ {a : ℕ+} {b : ℕ} (hab : 2 ≤ (a : ℕ) + b) {i : ℕ}
    (hi : 1 ≤ i) : linearBinEndpoint a b i < linearBinEndpoint a b (i + 1) := by
  have hf1 : 2 ≤ (linearBinFun a b 1 : ℕ) := by
    rw [coe_linearBinFun]
    have h1 : ((1 : ℕ+) : ℕ) = 1 := rfl
    rw [h1, mul_one]; exact hab
  have hstep := add_one_le_of_strictMono_pnat (strictMono_linearBinFun a b) hf1
    (linearBinEndpoint a b i)
  rw [← PNat.coe_lt_coe, linearBinEndpoint_succ hi]
  omega

private lemma linearBinEndpoint_ge_self {a : ℕ+} {b : ℕ} (hab : 2 ≤ (a : ℕ) + b) :
    ∀ i : ℕ, 1 ≤ i → i ≤ (linearBinEndpoint a b i : ℕ) := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hi with heq | hlt
    · have hi0 : i = 0 := by omega
      subst hi0; simp [linearBinEndpoint]
    · have hih := ih (by omega)
      have hstep := (PNat.coe_lt_coe _ _).mpr (linearBinEndpoint_lt_succ hab (by omega : 1 ≤ i))
      omega

private lemma linearBinInterval_find {a : ℕ+} {b : ℕ} (hab : 2 ≤ (a : ℕ) + b) (x : ℕ+) :
    ∃ i : ℕ, 1 ≤ i ∧ x < linearBinEndpoint a b (i + 1) := by
  refine ⟨(x : ℕ), x.pos, (PNat.coe_lt_coe _ _).mp ?_⟩
  have hge := linearBinEndpoint_ge_self hab ((x : ℕ) + 1) (by omega)
  omega

private noncomputable def linearBinIndex (a : ℕ+) (b : ℕ) (hab : 2 ≤ (a : ℕ) + b) (x : ℕ+) :
    ℕ := by
  classical
  exact Nat.find (linearBinInterval_find hab x)

private lemma linearBinIndex_spec {a : ℕ+} {b : ℕ} (hab : 2 ≤ (a : ℕ) + b) (x : ℕ+) :
    1 ≤ linearBinIndex a b hab x ∧
      linearBinEndpoint a b (linearBinIndex a b hab x) ≤ x ∧
      x < linearBinEndpoint a b (linearBinIndex a b hab x + 1) := by
  classical
  have hs := Nat.find_spec (linearBinInterval_find hab x)
  change 1 ≤ linearBinIndex a b hab x ∧ x < linearBinEndpoint a b (linearBinIndex a b hab x + 1)
    at hs
  refine ⟨hs.1, ?_, hs.2⟩
  rcases Nat.eq_or_lt_of_le hs.1 with h1 | _
  · rw [← h1]
    exact (PNat.coe_le_coe _ _).mp x.pos
  · by_contra hnot
    have hlt : x < linearBinEndpoint a b (linearBinIndex a b hab x) := lt_of_not_ge hnot
    have hmin : linearBinIndex a b hab x ≤ linearBinIndex a b hab x - 1 :=
      Nat.find_min' (linearBinInterval_find hab x)
        ⟨by omega, by simpa [Nat.sub_add_cancel hs.1] using hlt⟩
    omega

private lemma linearBinIndex_unique (a : ℕ+) (b : ℕ) {x : ℕ+} {i j : ℕ}
    (hle_i : linearBinEndpoint a b i ≤ x) (hlt_i : x < linearBinEndpoint a b (i + 1))
    (hle_j : linearBinEndpoint a b j ≤ x) (hlt_j : x < linearBinEndpoint a b (j + 1)) :
    i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hm : linearBinEndpoint a b (i + 1) ≤ linearBinEndpoint a b j :=
      iterate_le_of_strictMono_pnat (strictMono_linearBinFun a b) (by omega) 1
    exact absurd (lt_of_lt_of_le hlt_i (le_trans hm hle_j)) (lt_irrefl x)
  · rfl
  · have hm : linearBinEndpoint a b (j + 1) ≤ linearBinEndpoint a b i :=
      iterate_le_of_strictMono_pnat (strictMono_linearBinFun a b) (by omega) 1
    exact absurd (lt_of_lt_of_le hlt_j (le_trans hm hle_i)) (lt_irrefl x)

private noncomputable def linearBinColoring (a : ℕ+) (b : ℕ) (hab : 2 ≤ (a : ℕ) + b)
    (x : ℕ+) : Fin 2 :=
  ⟨(linearBinIndex a b hab x + 1) % 2, Nat.mod_lt _ (by decide)⟩

/-- `y = a * x + b` is not `2`-regular whenever `(a, b) ≠ (1, 0)` (i.e. `2 ≤ a + b`). -/
theorem not_isKRegular_two_linearBinEq {a : ℕ+} {b : ℕ} (hab : 2 ≤ (a : ℕ) + b) :
    ¬ IsKRegular 2 (linearBinEq a b) := by
  rw [isKRegular_iff]
  push Not
  refine ⟨linearBinColoring a b hab, ?_⟩
  have heq : linearBinEq a b = binFunEq (linearBinFun a b) :=
    funext fun v ↦ propext (linearBinEq_iff.trans binFunEq_iff.symm)
  rw [heq, hasMonoSolInf_binFunEq_iff]
  push Not
  intro x hcol
  have hx := linearBinIndex_spec hab x
  have hfx := linearBinIndex_spec hab (linearBinFun a b x)
  have hf := strictMono_linearBinFun a b
  have hle_fx : linearBinEndpoint a b (linearBinIndex a b hab x + 1) ≤ linearBinFun a b x := by
    rw [linearBinEndpoint_succ hx.1]; exact hf.monotone hx.2.1
  have hlt_fx : linearBinFun a b x < linearBinEndpoint a b (linearBinIndex a b hab x + 1 + 1) := by
    rw [linearBinEndpoint_succ (by omega)]; exact hf hx.2.2
  have hidx := linearBinIndex_unique a b hfx.2.1 hfx.2.2 hle_fx hlt_fx
  have hmod : (linearBinIndex a b hab x + 1) % 2 =
      (linearBinIndex a b hab (linearBinFun a b x) + 1) % 2 := congrArg Fin.val hcol
  rw [hidx] at hmod
  omega

/-- For `k ≥ 2`, `a ≥ 1`, `b ≥ 0` with `(a, b) ≠ (1, 0)`, the Rado number `R_k(y = ax + b)` does
not exist. -/
theorem not_hasRadoNumber_linearBinEq {k : ℕ} (hk : 2 ≤ k) {a : ℕ+} {b : ℕ}
    (hab : 2 ≤ (a : ℕ) + b) : ¬ HasRadoNumber k (linearBinEq a b) :=
  not_hasRadoNumber_of_not_isKRegular (by decide) hk (not_isKRegular_two_linearBinEq hab)

end NonexistenceLinearBin

/-! ### 2. `GR_k(y = x : E) = R_k(E)` and `GR_k(y = x + b : E) = k` -/

section IdAndLargeK

private lemma not_hasRainbowSol_linearBinId {κ : Type*} (n : ℕ) (χ : IccOne n → κ) :
    ¬ HasRainbowSol n (linearBinEq 1 0) χ := by
  have heq : linearBinEq 1 0 = binFunEq (linearBinFun 1 0) :=
    funext fun v ↦ propext (linearBinEq_iff.trans binFunEq_iff.symm)
  rw [heq, hasRainbowSol_binFunEq_iff]
  rintro ⟨x, y, hxy, hne⟩
  have hcoe := congrArg PNat.val hxy
  rw [coe_linearBinFun] at hcoe
  have ha : ((1 : ℕ+) : ℕ) = 1 := rfl
  rw [ha, one_mul, add_zero] at hcoe
  exact hne (congrArg χ (IccOne.ext (PNat.eq hcoe.symm)))

/-- Threshold equivalence between `GR_k(y = x : E)` and `R_k(E)`. -/
theorem isGallaiRadoThreshold_id_iff_isRadoThreshold {t : ℕ} (N k : ℕ)
    (E : (Fin t → ℕ+) → Prop) :
    IsGallaiRadoThreshold N k (linearBinEq 1 0) E ↔ IsRadoThreshold N k E := by
  rw [isGallaiRadoThreshold_iff, isRadoThreshold_iff]
  refine ⟨fun ⟨hk1, hN1, hkN, hall⟩ ↦ ⟨hk1, hN1, hkN, fun χ hχ ↦
      (hall N le_rfl χ hχ).resolve_left (not_hasRainbowSol_linearBinId N χ)⟩,
    fun ⟨hk1, hN1, hkN, hall⟩ ↦ ⟨hk1, hN1, hkN, fun n hn χ hχ ↦
      Or.inr ((isRadoThreshold_iff.mp ((isRadoThreshold_iff.mpr ⟨hk1, hN1, hkN, hall⟩).mono_le
        hn)).2.2.2 χ hχ)⟩⟩

/-- `GR_k(y = x : E)` exists iff `R_k(E)` exists. -/
theorem hasGallaiRadoNumber_id_iff_hasRadoNumber {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    HasGallaiRadoNumber k (linearBinEq 1 0) E ↔ HasRadoNumber k E := by
  simp only [hasGallaiRadoNumber_iff, hasRadoNumber_iff,
    isGallaiRadoThreshold_id_iff_isRadoThreshold]

/-- Equality of Gallai--Rado and Rado numbers for `y = x`: `GR_k(y = x : E) = R_k(E)`. -/
theorem gallaiRadoNumber_id_eq_radoNumber {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    gallaiRadoNumber k (linearBinEq 1 0) E = radoNumber k E := by
  rw [gallaiRadoNumber_def, radoNumber_def]
  congr 1; ext N; exact isGallaiRadoThreshold_id_iff_isRadoThreshold N k E

/-- For `b ≥ 1`, `k ≥ b + 1`, and `n ≥ k`, every exact `k`-coloring of `[n]` admits a rainbow
solution of `y = x + b`. -/
theorem forall_hasRainbowSol_shiftEq_of_ge {b k n : ℕ} (hb : 1 ≤ b) (hbk : b + 1 ≤ k)
    (hkn : k ≤ n) {χ : IccOne n → Fin k} (hχ : Function.Surjective χ) :
    HasRainbowSol n (shiftEq b) χ := by
  by_contra hno
  have hbn : b ≤ n := by omega
  have hmono := (no_rainbowSol_shiftEq_b_colors_iff hb hbn χ).mp hno
  let g : IccOne b → Fin k := fun ℓ ↦ χ (iccOneCastLE hbn ℓ)
  have hsurj : Function.Surjective g := fun c ↦ by
    obtain ⟨x, rfl⟩ := hχ c
    obtain ⟨ℓ, hxℓ⟩ := exists_mem_lambdaClassInf_shift hb x.val
    have hself : iccOneCastLE hbn ℓ ∈ lambdaClassFin (shiftFun b) n ℓ.val := by
      simpa [val_iccOneCastLE] using self_mem_lambdaClassFin (shiftFun b) (iccOneCastLE hbn ℓ)
    have hx_mem : x ∈ lambdaClassFin (shiftFun b) n ℓ.val :=
      mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp hxℓ)
    exact ⟨ℓ, (isMonoLambdaClass_iff.mp (hmono ℓ)) (iccOneCastLE hbn ℓ) x hself hx_mem⟩
  have hle := Fintype.card_le_of_surjective g hsurj
  simp only [card_iccOne, Fintype.card_fin] at hle
  omega

/-- For `b ≥ 1`, `k ≥ b + 1`, and an arbitrary equation `E`, the Gallai--Rado number
`GR_k(y = x + b : E)` exists and equals `k`. -/
theorem gallaiRadoNumber_shiftEq_of_ge {t : ℕ} {b k : ℕ} (hb : 1 ≤ b) (hbk : b + 1 ≤ k)
    (E : (Fin t → ℕ+) → Prop) :
    HasGallaiRadoNumber k (shiftEq b) E ∧ gallaiRadoNumber k (shiftEq b) E = k := by
  have hub := gallaiRadoNumber_le_of_forall (by omega : 1 ≤ k) (by omega : 1 ≤ k) le_rfl
    (E₁ := shiftEq b) (E₂ := E)
    fun n hn χ hχ ↦ Or.inl (forall_hasRainbowSol_shiftEq_of_ge hb hbk hn hχ)
  exact ⟨hub.1, le_antisymm hub.2
    (isGallaiRadoThreshold_iff.mp (isGallaiRadoThreshold_gallaiRadoNumber hub.1)).2.2.1⟩

end IdAndLargeK

/-! ### 3. Linear Equations `GR_b(y = x + b : y = ∑ a_i x_i + c)` and Repairs -/

section MultivariateLinear

/-- Valid residue classes `ℓ ∈ [b]` satisfying `∑ a_i * ℓ + c - ℓ ≡ 0 (mod b)`. -/
def validLinearRes {t : ℕ} (a : Fin t → ℕ+) (b c : ℕ) : Finset (IccOne b) :=
  Finset.univ.filter
    (fun ℓ ↦ (b : ℤ) ∣ (∑ i : Fin t, (a i : ℤ)) * (ℓ.val : ℤ) + (c : ℤ) - (ℓ.val : ℤ))

/-- Definitional unfolding of `validLinearRes`. -/
theorem validLinearRes_def {t : ℕ} (a : Fin t → ℕ+) (b c : ℕ) :
    validLinearRes a b c =
      Finset.univ.filter
        (fun ℓ ↦ (b : ℤ) ∣ (∑ i : Fin t, (a i : ℤ)) * (ℓ.val : ℤ) + (c : ℤ) - (ℓ.val : ℤ)) :=
  by rfl

@[simp, grind =] theorem mem_validLinearRes_iff {t : ℕ} {a : Fin t → ℕ+} {b c : ℕ}
    {ℓ : IccOne b} :
    ℓ ∈ validLinearRes a b c ↔
      (b : ℤ) ∣ (∑ i : Fin t, (a i : ℤ)) * (ℓ.val : ℤ) + (c : ℤ) - (ℓ.val : ℤ) := by
  simp [validLinearRes]

/-- Minimum element `ℓ_min` of `validLinearRes a b c` with respect to `.val`. -/
def minValidLinearRes {t : ℕ} (a : Fin t → ℕ+) (b c : ℕ)
    (hnon : (validLinearRes a b c).Nonempty) : IccOne b :=
  let vals := (validLinearRes a b c).image (fun ℓ : IccOne b ↦ (ℓ.val : ℕ))
  let m : ℕ := vals.min' (hnon.image _)
  have hm_mem : m ∈ vals := Finset.min'_mem vals (hnon.image _)
  ⟨⟨m, by rcases Finset.mem_image.mp hm_mem with ⟨ℓ, _, hℓ⟩; exact hℓ ▸ ℓ.val.pos⟩,
    by rcases Finset.mem_image.mp hm_mem with ⟨ℓ, _, hℓ⟩; change m ≤ b; rw [← hℓ]; exact ℓ.le⟩

/-- `minValidLinearRes a b c hnon` belongs to `validLinearRes a b c`. -/
theorem minValidLinearRes_mem {t : ℕ} (a : Fin t → ℕ+) (b c : ℕ)
    (hnon : (validLinearRes a b c).Nonempty) :
    minValidLinearRes a b c hnon ∈ validLinearRes a b c := by
  let vals := (validLinearRes a b c).image (fun ℓ : IccOne b ↦ (ℓ.val : ℕ))
  rcases Finset.mem_image.mp (Finset.min'_mem vals (hnon.image _)) with ⟨ℓ, hℓ, hval⟩
  exact (IccOne.ext (PNat.eq hval) : ℓ = minValidLinearRes a b c hnon) ▸ hℓ

/-- Minimality of `minValidLinearRes a b c hnon` among elements of `validLinearRes a b c`. -/
theorem minValidLinearRes_le {t : ℕ} (a : Fin t → ℕ+) (b c : ℕ)
    (hnon : (validLinearRes a b c).Nonempty) {ℓ : IccOne b} (hℓ : ℓ ∈ validLinearRes a b c) :
    (minValidLinearRes a b c hnon).val ≤ ℓ.val :=
  (PNat.coe_le_coe _ _).mp (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hℓ))

/-- Uniqueness characterization of `minValidLinearRes a b c hnon`. -/
theorem minValidLinearRes_eq_of_isLeast {t : ℕ} {a : Fin t → ℕ+} {b c : ℕ}
    (hnon : (validLinearRes a b c).Nonempty) {ℓ₀ : IccOne b} (hℓ₀ : ℓ₀ ∈ validLinearRes a b c)
    (hmin : ∀ ℓ ∈ validLinearRes a b c, ℓ₀.val ≤ ℓ.val) :
    minValidLinearRes a b c hnon = ℓ₀ :=
  IccOne.ext (le_antisymm (minValidLinearRes_le a b c hnon hℓ₀)
    (hmin _ (minValidLinearRes_mem a b c hnon)))

private def modShiftColoringInf (b : ℕ) (hb : 1 ≤ b) (x : ℕ+) : Fin b :=
  ⟨((x : ℕ) - 1) % b, Nat.mod_lt _ (by omega)⟩

private lemma modShiftColoringInf_surjective {b : ℕ} (hb : 1 ≤ b) :
    Function.Surjective (modShiftColoringInf b hb) := fun r ↦
  ⟨⟨r.1 + 1, Nat.succ_pos r.1⟩, Fin.ext (by simpa [modShiftColoringInf] using Nat.mod_eq_of_lt r.2)⟩

private lemma modShiftColoringInf_no_rainbow {b : ℕ} (hb : 1 ≤ b) :
    ¬ HasRainbowSolInf (shiftEq b) (modShiftColoringInf b hb) := by
  have heq : shiftEq b = binFunEq (shiftFun b) :=
    funext fun v ↦ propext (shiftEq_iff.trans binFunEq_iff.symm)
  rw [heq, hasRainbowSolInf_binFunEq_iff]
  push Not; intro x; refine Fin.ext ?_
  change ((x : ℕ) - 1) % b = ((shiftFun b x : ℕ) - 1) % b
  rw [coe_shiftFun]
  have hx := x.pos
  have hsub : (x : ℕ) + b - 1 = ((x : ℕ) - 1) + b := by omega
  rw [hsub, Nat.add_mod_right]

private def modShiftColoringFin (n b : ℕ) (hb : 1 ≤ b) (x : IccOne n) : Fin b :=
  modShiftColoringInf b hb x.val

private lemma modShiftColoringFin_surjective {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    Function.Surjective (modShiftColoringFin n b hb) := fun r ↦
  ⟨⟨⟨r.1 + 1, Nat.succ_pos r.1⟩, by change r.1 + 1 ≤ n; omega⟩,
    Fin.ext (by simpa [modShiftColoringFin, modShiftColoringInf] using Nat.mod_eq_of_lt r.2)⟩

private lemma modShiftColoringFin_no_rainbow {n b : ℕ} (hb : 1 ≤ b) :
    ¬ HasRainbowSol n (shiftEq b) (modShiftColoringFin n b hb) :=
  fun h ↦ modShiftColoringInf_no_rainbow hb h.to_inf

private lemma pnat_eq_res_add_mul {b : ℕ} (hb : 1 ≤ b) (x : ℕ+) (r : Fin b)
    (hr : modShiftColoringInf b hb x = r) :
    (x : ℕ) = r.1 + 1 + (((x : ℕ) - 1) / b) * b := by
  have hmod : ((x : ℕ) - 1) % b = r.1 := congrArg Fin.val hr
  have hdiv := Nat.div_add_mod ((x : ℕ) - 1) b
  have hx := x.pos; rw [mul_comm] at hdiv; omega

private lemma mem_validLinearRes_of_mod {t b c : ℕ} (hb : 1 ≤ b) {a : Fin t → ℕ+}
    {v : Fin (t + 1) → ℕ+} (hv : linearSumEq a c v) (r : Fin b)
    (hcol : ∀ j : Fin (t + 1), modShiftColoringInf b hb (v j) = r) :
    (⟨⟨r.1 + 1, Nat.succ_pos r.1⟩, by change r.1 + 1 ≤ b; exact r.2⟩ : IccOne b) ∈
      validLinearRes a b c := by
  let ℓ : IccOne b := ⟨⟨r.1 + 1, Nat.succ_pos r.1⟩, by change r.1 + 1 ≤ b; exact r.2⟩
  let q : Fin t → ℕ := fun i ↦ ((v i.castSucc : ℕ) - 1) / b
  let qy : ℕ := ((v (Fin.last t) : ℕ) - 1) / b
  have hxi : ∀ i : Fin t, (v i.castSucc : ℕ) = (ℓ.val : ℕ) + q i * b := fun i ↦
    pnat_eq_res_add_mul hb (v i.castSucc) r (hcol i.castSucc)
  have hy : (v (Fin.last t) : ℕ) = (ℓ.val : ℕ) + qy * b :=
    pnat_eq_res_add_mul hb (v (Fin.last t)) r (hcol (Fin.last t))
  have hsum_nat : (ℓ.val : ℕ) + qy * b =
      (∑ i : Fin t, (a i : ℕ)) * (ℓ.val : ℕ) + (∑ i : Fin t, (a i : ℕ) * q i) * b + c := by
    rw [← hy, linearSumEq_iff.mp hv]
    have h1 : ∑ i : Fin t, (a i : ℕ) * (v i.castSucc : ℕ) =
        ∑ i : Fin t, ((a i : ℕ) * (ℓ.val : ℕ) + (a i : ℕ) * q i * b) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hxi i]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [mem_validLinearRes_iff]
  refine ⟨(qy : ℤ) - ∑ i : Fin t, (a i : ℤ) * (q i : ℤ), ?_⟩
  have hsum_int : ((ℓ.val : ℕ) : ℤ) + (qy : ℤ) * (b : ℤ) =
      (∑ i : Fin t, (a i : ℤ)) * (ℓ.val : ℤ) + (∑ i : Fin t, (a i : ℤ) * (q i : ℤ)) * (b : ℤ) +
        (c : ℤ) := by exact_mod_cast hsum_nat
  linarith

private lemma mul_sum_add_eq_add_mul_of_mem {t b c : ℕ} (ht : 1 ≤ t) {a : Fin t → ℕ+}
    {ℓ : IccOne b} (hℓ : ℓ ∈ validLinearRes a b c) :
    ∃ k : ℕ, (ℓ.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c = (ℓ.val : ℕ) + k * b := by
  rcases mem_validLinearRes_iff.mp hℓ with ⟨z, hz⟩
  have hS : 1 ≤ ∑ i : Fin t, (a i : ℕ) :=
    le_trans (a ⟨0, ht⟩).pos (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i : ℕ))
      (Finset.mem_univ (⟨0, ht⟩ : Fin t)))
  have hmul : (ℓ.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) =
      (ℓ.val : ℕ) + (∑ i : Fin t, (a i : ℕ) - 1) * (ℓ.val : ℕ) := by
    rw [mul_comm]; conv_lhs => rw [← Nat.sub_add_cancel hS]
    rw [add_mul, one_mul, add_comm]
  have hz_eq : (((∑ i : Fin t, (a i : ℕ) - 1) * (ℓ.val : ℕ) + c : ℕ) : ℤ) = (b : ℤ) * z := by
    have hcast : ((∑ i : Fin t, (a i : ℕ) - 1 : ℕ) : ℤ) = (∑ i : Fin t, (a i : ℤ)) - 1 := by
      rw [Nat.cast_sub hS]; push_cast; rfl
    push_cast; rw [hcast]; linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ℓ.val.pos ℓ.le
  have hz_nonneg : 0 ≤ (b : ℤ) * z := hz_eq ▸ Nat.cast_nonneg _
  have hz_nn : 0 ≤ z := by nlinarith
  lift z to ℕ using hz_nn
  have hnat : (∑ i : Fin t, (a i : ℕ) - 1) * (ℓ.val : ℕ) + c = b * z := by exact_mod_cast hz_eq
  exact ⟨z, by rw [hmul, add_assoc, hnat, mul_comm b z]⟩

private lemma b_add_one_le_of_nontriv {t b c : ℕ} (ht : 1 ≤ t) {a : Fin t → ℕ+}
    {ℓ : IccOne b} (hℓ : ℓ ∈ validLinearRes a b c)
    (hnontriv : ¬ (t = 1 ∧ ∃ h : 0 < t, a ⟨0, h⟩ = 1 ∧ c = 0)) :
    b + 1 ≤ (ℓ.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c := by
  obtain ⟨k, hk⟩ := mul_sum_add_eq_add_mul_of_mem ht hℓ
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0; simp only [zero_mul, add_zero] at hk
    have hS : 1 ≤ ∑ i : Fin t, (a i : ℕ) :=
      le_trans (a ⟨0, ht⟩).pos (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i : ℕ))
        (Finset.mem_univ (⟨0, ht⟩ : Fin t)))
    have := Nat.le_mul_of_pos_right (ℓ.val : ℕ) hS
    have hS1 : ∑ i : Fin t, (a i : ℕ) = 1 :=
      Nat.mul_left_cancel ℓ.val.pos
        (by omega : (ℓ.val : ℕ) * ∑ i : Fin t, (a i : ℕ) = (ℓ.val : ℕ) * 1)
    have ht1 : t = 1 := by
      have hge : t ≤ ∑ i : Fin t, (a i : ℕ) := by
        simpa using Finset.sum_le_sum
          fun i (_ : i ∈ Finset.univ) ↦ show 1 ≤ (a i : ℕ) from (a i).pos
      omega
    apply hnontriv; refine ⟨ht1, ht, ?_, by omega⟩
    subst ht1; rw [Fin.sum_univ_one] at hS1; exact PNat.eq hS1
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
  have hℓ1 : 1 ≤ (ℓ.val : ℕ) := ℓ.val.pos
  nlinarith

/-- Nonexistence branch for `linearSumEq`: when `validLinearRes a b c = ∅` (`b ≥ 2`),
`GR_b(y = x + b : y = ∑ a_i x_i + c)` does not exist. -/
theorem not_hasGallaiRadoNumber_shiftEq_linearSumEq {t b c : ℕ} (hb : 2 ≤ b) (a : Fin t → ℕ+)
    (hempty : validLinearRes a b c = ∅) :
    ¬ HasGallaiRadoNumber b (shiftEq b) (linearSumEq a c) := by
  have hb1 : 1 ≤ b := by omega
  refine not_hasGallaiRadoNumber_of_inf (modShiftColoringInf b hb1)
    (modShiftColoringInf_surjective hb1) (modShiftColoringInf_no_rainbow hb1) ?_
  intro hmono; rcases hasMonoSolInf_iff.mp hmono with ⟨v, hv, r, hr⟩
  exact absurd (mem_validLinearRes_of_mod hb1 hv r hr) (hempty ▸ Finset.notMem_empty _)

/-- Nonexistence branch for `linearSumDistinctEq`: when `validLinearRes a b c = ∅` (`b ≥ 2`),
`GR_b(y = x + b : y = ∑ a_i x_i + c, x_i distinct)` does not exist. -/
theorem not_hasGallaiRadoNumber_shiftEq_linearSumDistinctEq {t b c : ℕ} (hb : 2 ≤ b)
    (a : Fin t → ℕ+) (hempty : validLinearRes a b c = ∅) :
    ¬ HasGallaiRadoNumber b (shiftEq b) (linearSumDistinctEq a c) := by
  have hb1 : 1 ≤ b := by omega
  refine not_hasGallaiRadoNumber_of_inf (modShiftColoringInf b hb1)
    (modShiftColoringInf_surjective hb1) (modShiftColoringInf_no_rainbow hb1) ?_
  intro hmono; rcases hasMonoSolInf_iff.mp hmono with ⟨v, hv, r, hr⟩
  exact absurd (mem_validLinearRes_of_mod hb1 (linearSumDistinctEq_iff.mp hv).1 r hr)
    (hempty ▸ Finset.notMem_empty _)

/-- Repaired exact formula for `GR_b(y = x + b : y = ∑ a_i x_i + c)` (`t ≥ 1`, `b ≥ 2`): when
`validLinearRes a b c` is nonempty with minimum `ℓ_min`, the Gallai--Rado number exists and equals
`max b (ℓ_min * ∑ a_i + c)`. -/
theorem gallaiRadoNumber_shiftEq_linearSumEq {t b c : ℕ} (ht : 1 ≤ t) (hb : 2 ≤ b)
    (a : Fin t → ℕ+) (hnon : (validLinearRes a b c).Nonempty) :
    HasGallaiRadoNumber b (shiftEq b) (linearSumEq a c) ∧
      gallaiRadoNumber b (shiftEq b) (linearSumEq a c) =
        max b (((minValidLinearRes a b c hnon).val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c) := by
  let ℓ_min := minValidLinearRes a b c hnon
  let y_val : ℕ := (ℓ_min.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c
  let N : ℕ := max b y_val
  have hb1 : 1 ≤ b := by omega
  have hN_ge_b : b ≤ N := le_max_left b y_val
  have hy_pos : 0 < y_val := by
    have hS : 1 ≤ ∑ i : Fin t, (a i : ℕ) :=
      le_trans (a ⟨0, ht⟩).pos (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i : ℕ))
        (Finset.mem_univ (⟨0, ht⟩ : Fin t)))
    exact Nat.add_pos_left (Nat.mul_pos ℓ_min.val.pos hS) c
  have hub : HasGallaiRadoNumber b (shiftEq b) (linearSumEq a c) ∧
      gallaiRadoNumber b (shiftEq b) (linearSumEq a c) ≤ N := by
    refine gallaiRadoNumber_le_of_forall hb1 (by omega) hN_ge_b fun n hn χ hχ ↦ ?_
    by_cases hrain : HasRainbowSol n (shiftEq b) χ
    · exact Or.inl hrain
    · refine Or.inr ?_
      have hbn : b ≤ n := le_trans hN_ge_b hn
      have hmono := (no_rainbowSol_shiftEq_b_colors_iff hb1 hbn χ).mp hrain
      obtain ⟨k, hk⟩ := mul_sum_add_eq_add_mul_of_mem ht (minValidLinearRes_mem a b c hnon)
      let x₀ : IccOne n := iccOneCastLE hbn ℓ_min
      let y : IccOne n := ⟨⟨y_val, hy_pos⟩, le_trans (le_max_right b y_val) hn⟩
      let v : Fin (t + 1) → IccOne n := Fin.snoc (α := fun _ ↦ IccOne n) (fun _ ↦ x₀) y
      refine hasMonoSol_iff.mpr ⟨v, ?_, χ x₀, fun j ↦ ?_⟩
      · rw [linearSumEq_iff]
        simp only [v, Fin.snoc_last, Fin.snoc_castSucc, x₀, val_iccOneCastLE]
        change y_val = ∑ i : Fin t, (a i : ℕ) * (ℓ_min.val : ℕ) + c
        rw [← Finset.sum_mul, mul_comm]
      · refine Fin.lastCases ?_ (fun i ↦ by simp [v]) j
        have hx₀ : x₀ ∈ lambdaClassFin (shiftFun b) n ℓ_min.val := by
          simpa [x₀, val_iccOneCastLE] using self_mem_lambdaClassFin (shiftFun b) x₀
        simpa [v] using (isMonoLambdaClass_iff.mp (hmono ℓ_min)) y x₀
          (mem_lambdaClassFin_shift_iff.mpr ⟨k, hk⟩) hx₀
  refine ⟨hub.1, le_antisymm hub.2 ?_⟩
  change N ≤ gallaiRadoNumber b (shiftEq b) (linearSumEq a c)
  by_cases hle : y_val ≤ b
  · rw [show N = b from max_eq_left hle]
    exact (isGallaiRadoThreshold_iff.mp (isGallaiRadoThreshold_gallaiRadoNumber hub.1)).2.2.1
  · have hb_lt : b < y_val := lt_of_not_ge hle
    rw [show N = y_val from max_eq_right (le_of_lt hb_lt)]
    refine le_gallaiRadoNumber_of_not hub.1 (modShiftColoringFin (y_val - 1) b hb1)
      (modShiftColoringFin_surjective hb1 (by omega)) (modShiftColoringFin_no_rainbow hb1) ?_
    intro hmono; rcases hasMonoSol_iff.mp hmono with ⟨v, hv, r, hr⟩
    have hv' : linearSumEq a c (fun j ↦ (v j).val) := hv
    have hmin_nat : (ℓ_min.val : ℕ) ≤ r.1 + 1 :=
      (PNat.coe_le_coe _ _).mpr (minValidLinearRes_le a b c hnon
        (mem_validLinearRes_of_mod hb1 hv' r hr))
    have hxi_ge : ∀ i : Fin t, (ℓ_min.val : ℕ) ≤ ((v i.castSucc).val : ℕ) := fun i ↦ by
      have hres := pnat_eq_res_add_mul hb1 (v i.castSucc).val r (hr i.castSucc); omega
    have hsum_le : y_val ≤ ((v (Fin.last t)).val : ℕ) := by
      rw [linearSumEq_iff.mp hv']
      have h1 : y_val = ∑ i : Fin t, (a i : ℕ) * (ℓ_min.val : ℕ) + c := by
        dsimp only [y_val]; rw [← Finset.sum_mul, mul_comm]
      conv_lhs => rw [h1]
      exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hxi_ge i)) c
    have hy_le : ((v (Fin.last t)).val : ℕ) ≤ y_val - 1 := (v (Fin.last t)).le
    omega

/-- Explicit trivial-case split of `gallaiRadoNumber_shiftEq_linearSumEq`: when `t = 1`, `a 0 = 1`,
and `c = 0`, `GR_b(y = x + b : y = x) = b`. -/
theorem gallaiRadoNumber_shiftEq_linearSumEq_of_triv {t b c : ℕ} (ht : 1 ≤ t) (hb : 2 ≤ b)
    (a : Fin t → ℕ+) (hnon : (validLinearRes a b c).Nonempty)
    (htriv : t = 1 ∧ ∃ h : 0 < t, a ⟨0, h⟩ = 1 ∧ c = 0) :
    gallaiRadoNumber b (shiftEq b) (linearSumEq a c) = b := by
  rcases htriv with ⟨rfl, _, ha0, rfl⟩
  rw [(gallaiRadoNumber_shiftEq_linearSumEq ht hb a hnon).2]
  let oneRes : IccOne b := ⟨⟨1, Nat.one_pos⟩, by change 1 ≤ b; omega⟩
  have ha0' : a 0 = 1 := ha0
  have h1 : oneRes ∈ validLinearRes a b 0 := by
    rw [mem_validLinearRes_iff, Fin.sum_univ_one]
    have ha1 : (a 0 : ℤ) = 1 := by simp [ha0']
    have hval1 : (oneRes.val : ℤ) = 1 := rfl
    rw [ha1, hval1]; norm_num
  have hmin1 : ((minValidLinearRes a b 0 hnon).val : ℕ) = 1 := by
    rw [minValidLinearRes_eq_of_isLeast hnon h1 fun ℓ _ ↦ ℓ.val.pos]; rfl
  have ha_sum : ∑ i : Fin 1, (a i : ℕ) = 1 := by
    rw [Fin.sum_univ_one]; exact congrArg PNat.val ha0'
  rw [hmin1, ha_sum]; exact max_eq_left (by omega)

/-- Explicit nontrivial-case split of `gallaiRadoNumber_shiftEq_linearSumEq`: whenever
`¬(t = 1 ∧ a 0 = 1 ∧ c = 0)`, `GR_b(y = x + b : y = ∑ a_i x_i + c) = ℓ_min * ∑ a_i + c` (and is
strictly greater than `b`). -/
theorem gallaiRadoNumber_shiftEq_linearSumEq_of_nontriv {t b c : ℕ} (ht : 1 ≤ t) (hb : 2 ≤ b)
    (a : Fin t → ℕ+) (hnon : (validLinearRes a b c).Nonempty)
    (hnontriv : ¬ (t = 1 ∧ ∃ h : 0 < t, a ⟨0, h⟩ = 1 ∧ c = 0)) :
    gallaiRadoNumber b (shiftEq b) (linearSumEq a c) =
        ((minValidLinearRes a b c hnon).val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c ∧
      b < ((minValidLinearRes a b c hnon).val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c := by
  have hb_lt := b_add_one_le_of_nontriv ht (minValidLinearRes_mem a b c hnon) hnontriv
  rw [(gallaiRadoNumber_shiftEq_linearSumEq ht hb a hnon).2, max_eq_right (by omega)]
  exact ⟨rfl, by omega⟩

private lemma le_of_strictMono_fin {t : ℕ} {f : Fin t → ℕ} (hf : StrictMono f) :
    ∀ i : Fin t, i.1 ≤ f i := by
  rintro ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hprev : m ≤ f ⟨m, by omega⟩ := ih (by omega)
    have hlt := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m) : (⟨m, by omega⟩ : Fin t) < ⟨m + 1, hm⟩)
    change m + 1 ≤ f ⟨m + 1, hm⟩; omega

/-- Repaired distinct-variable antitone theorem for the paper's stated linear formula: when
`t ≥ 1`, `b ≥ 2`, `validLinearRes a b c` is nonempty, `a` is antitone (`a 0 ≥ a 1 ≥ ...`), and
`(t ≥ 2 ∨ a 0 ≠ 1 ∨ c ≠ 0)`, `GR_b(y = x + b : y = ∑ a_i x_i + c, x_i distinct)` equals
`∑ i, (ℓ_min + i * b) * a_i + c`. -/
theorem gallaiRadoNumber_shiftEq_linearSumDistinctEq {t b c : ℕ} (ht : 1 ≤ t) (hb : 2 ≤ b)
    (a : Fin t → ℕ+) (ha : Antitone a) (hnon : (validLinearRes a b c).Nonempty)
    (hcase : 2 ≤ t ∨ ∃ h : 0 < t, a ⟨0, h⟩ ≠ 1 ∨ c ≠ 0) :
    HasGallaiRadoNumber b (shiftEq b) (linearSumDistinctEq a c) ∧
      gallaiRadoNumber b (shiftEq b) (linearSumDistinctEq a c) =
        ∑ i : Fin t, (((minValidLinearRes a b c hnon).val : ℕ) + i.1 * b) * (a i : ℕ) + c := by
  let ℓ_min := minValidLinearRes a b c hnon
  let N : ℕ := ∑ i : Fin t, ((ℓ_min.val : ℕ) + i.1 * b) * (a i : ℕ) + c
  have hb1 : 1 ≤ b := by omega
  have hnontriv : ¬ (t = 1 ∧ ∃ h : 0 < t, a ⟨0, h⟩ = 1 ∧ c = 0) := by
    rintro ⟨rfl, _, ha0, rfl⟩
    rcases hcase with h2 | ⟨_, hne⟩
    · omega
    · exact hne.elim (fun h1 ↦ h1 ha0) (fun hc0 ↦ hc0 rfl)
  have hb_lt : b + 1 ≤ N := by
    have h1 := b_add_one_le_of_nontriv ht (minValidLinearRes_mem a b c hnon) hnontriv
    have h2 : (ℓ_min.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c ≤ N := by
      dsimp only [N]; rw [Finset.mul_sum]
      exact Nat.add_le_add_right
        (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) c
    exact le_trans h1 h2
  have hub : HasGallaiRadoNumber b (shiftEq b) (linearSumDistinctEq a c) ∧
      gallaiRadoNumber b (shiftEq b) (linearSumDistinctEq a c) ≤ N := by
    refine gallaiRadoNumber_le_of_forall hb1 (by omega) (by omega) fun n hn χ hχ ↦ ?_
    by_cases hrain : HasRainbowSol n (shiftEq b) χ
    · exact Or.inl hrain
    · refine Or.inr ?_
      have hbn : b ≤ n := by omega
      have hmono := (no_rainbowSol_shiftEq_b_colors_iff hb1 hbn χ).mp hrain
      obtain ⟨k, hk⟩ := mul_sum_add_eq_add_mul_of_mem ht (minValidLinearRes_mem a b c hnon)
      have hx_le : ∀ i : Fin t, (ℓ_min.val : ℕ) + i.1 * b ≤ n := fun i ↦ by
        have hterm := Nat.le_mul_of_pos_right ((ℓ_min.val : ℕ) + i.1 * b) (a i).pos
        have hsum := Finset.single_le_sum
          (f := fun j : Fin t ↦ ((ℓ_min.val : ℕ) + j.1 * b) * (a j : ℕ))
          (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      let x : Fin t → IccOne n := fun i ↦
        ⟨⟨(ℓ_min.val : ℕ) + i.1 * b, Nat.add_pos_left ℓ_min.val.pos _⟩, hx_le i⟩
      let y : IccOne n := ⟨⟨N, by omega⟩, hn⟩
      let x₀ : IccOne n := iccOneCastLE hbn ℓ_min
      let v : Fin (t + 1) → IccOne n := Fin.snoc (α := fun _ ↦ IccOne n) x y
      have hx₀_mem : x₀ ∈ lambdaClassFin (shiftFun b) n ℓ_min.val := by
        simpa [x₀, val_iccOneCastLE] using self_mem_lambdaClassFin (shiftFun b) x₀
      have hy_mem : y ∈ lambdaClassFin (shiftFun b) n ℓ_min.val := by
        refine mem_lambdaClassFin_shift_iff.mpr ⟨k + ∑ i : Fin t, i.1 * (a i : ℕ), ?_⟩
        have hsum : ∑ i : Fin t, ((ℓ_min.val : ℕ) + i.1 * b) * (a i : ℕ) =
            (ℓ_min.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) +
              (∑ i : Fin t, i.1 * (a i : ℕ)) * b := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hk' : (ℓ_min.val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c = (ℓ_min.val : ℕ) + k * b := hk
        change N = (ℓ_min.val : ℕ) + (k + ∑ i : Fin t, i.1 * (a i : ℕ)) * b
        dsimp only [N]; linarith [hsum, hk']
      have hx_inj : Function.Injective (fun i : Fin t ↦ (x i).val) := fun i j hij ↦ by
        have hval : (ℓ_min.val : ℕ) + i.1 * b = (ℓ_min.val : ℕ) + j.1 * b := congrArg PNat.val hij
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (by omega : i.1 * b = j.1 * b))
      refine hasMonoSol_iff.mpr ⟨v, ?_, χ x₀, fun j ↦ ?_⟩
      · rw [linearSumDistinctEq_iff, linearSumEq_iff]
        refine ⟨?_, fun i j hij ↦ hx_inj (by simpa [v] using hij)⟩
        simp only [v, Fin.snoc_last, Fin.snoc_castSucc]
        change N = ∑ i : Fin t, (a i : ℕ) * ((x i).val : ℕ) + c
        exact congrArg (· + c) (Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans rfl)
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [v] using (isMonoLambdaClass_iff.mp (hmono ℓ_min)) y x₀ hy_mem hx₀_mem
        · have hx_mem : x i ∈ lambdaClassFin (shiftFun b) n ℓ_min.val :=
            mem_lambdaClassFin_shift_iff.mpr ⟨i.1, rfl⟩
          simpa [v] using (isMonoLambdaClass_iff.mp (hmono ℓ_min)) (x i) x₀ hx_mem hx₀_mem
  refine ⟨hub.1, le_antisymm hub.2 ?_⟩
  refine le_gallaiRadoNumber_of_not hub.1 (modShiftColoringFin (N - 1) b hb1)
    (modShiftColoringFin_surjective hb1 (by omega)) (modShiftColoringFin_no_rainbow hb1) ?_
  intro hmono; rcases hasMonoSol_iff.mp hmono with ⟨v, hv, r, hr⟩
  rcases linearSumDistinctEq_iff.mp hv with ⟨hv_eq, hv_inj⟩
  have hmin_nat : (ℓ_min.val : ℕ) ≤ r.1 + 1 :=
    (PNat.coe_le_coe _ _).mpr (minValidLinearRes_le a b c hnon
      (mem_validLinearRes_of_mod hb1 hv_eq r hr))
  let q : Fin t → ℕ := fun i ↦ (((v i.castSucc).val : ℕ) - 1) / b
  have hv_repr : ∀ i : Fin t, ((v i.castSucc).val : ℕ) = r.1 + 1 + q i * b := fun i ↦
    pnat_eq_res_add_mul hb1 (v i.castSucc).val r (hr i.castSucc)
  let σ : Equiv.Perm (Fin t) := Tuple.sort q
  have hq_mono : Monotone (q ∘ σ) := Tuple.monotone_sort q
  have hq_bound : ∀ i : Fin t, i.1 ≤ q (σ i) := le_of_strictMono_fin
    (hq_mono.strictMono_of_injective (Function.Injective.comp
      (show Function.Injective q from fun i j hij ↦
        hv_inj (PNat.eq (by rw [hv_repr i, hv_repr j, hij]))) σ.injective))
  let f : Fin t → ℤ := fun i ↦ (((v (σ i).castSucc).val : ℕ) : ℤ)
  let g : Fin t → ℤ := fun i ↦ ((a i : ℕ) : ℤ)
  have hf_mono : Monotone f := fun i j hij ↦ Int.ofNat_le.mpr (by
    rw [hv_repr (σ i), hv_repr (σ j)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b (hq_mono hij)) _)
  have hrearr := (hf_mono.antivary fun _ _ hij ↦
    Int.ofNat_le.mpr ((PNat.coe_le_coe _ _).mpr (ha hij))).sum_mul_le_sum_mul_comp_perm (σ := σ)
  have hperm_eq : ∑ i : Fin t, f i * g (σ i) =
      ∑ i : Fin t, (((v i.castSucc).val : ℕ) : ℤ) * ((a i : ℕ) : ℤ) :=
    Equiv.sum_comp σ (fun i ↦ (((v i.castSucc).val : ℕ) : ℤ) * ((a i : ℕ) : ℤ))
  have hterm_le : ∑ i : Fin t, (((ℓ_min.val : ℕ) + i.1 * b : ℕ) : ℤ) * g i ≤
      ∑ i : Fin t, f i * g i := Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by
      rw [hv_repr (σ i)]; exact Nat.add_le_add hmin_nat (Nat.mul_le_mul_right b (hq_bound i))))
      (Nat.cast_nonneg _)
  have hsum_int : ((∑ i : Fin t, ((ℓ_min.val : ℕ) + i.1 * b) * (a i : ℕ) : ℕ) : ℤ) ≤
      ((∑ i : Fin t, ((v i.castSucc).val : ℕ) * (a i : ℕ) : ℕ) : ℤ) := by
    push_cast; exact le_trans hterm_le (hrearr.trans_eq hperm_eq)
  have hN_le : N ≤ ((v (Fin.last t)).val : ℕ) := by
    dsimp only [N]; rw [linearSumEq_iff.mp hv_eq]
    exact Nat.add_le_add_right ((Int.ofNat_le.mp hsum_int).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)) c
  have hv_le : ((v (Fin.last t)).val : ℕ) ≤ N - 1 := (v (Fin.last t)).le
  omega

/-! ### 4. Literal Disproof Theorems (`README.md#formalization-notes`) -/

private lemma schur_minValidLinearRes :
    ∃ hnon : (validLinearRes ![(1 : ℕ+), 1] 2 0).Nonempty,
      ((minValidLinearRes ![(1 : ℕ+), 1] 2 0 hnon).val : ℕ) = 2 := by
  let a : Fin 2 → ℕ+ := ![(1 : ℕ+), 1]
  let res2 : IccOne 2 := ⟨⟨2, by decide⟩, le_rfl⟩
  have h2 : res2 ∈ validLinearRes a 2 0 := by rw [mem_validLinearRes_iff, Fin.sum_univ_two]; decide
  have hnon : (validLinearRes a 2 0).Nonempty := ⟨res2, h2⟩
  refine ⟨hnon, ?_⟩
  have hmin : minValidLinearRes a 2 0 hnon = res2 := by
    refine minValidLinearRes_eq_of_isLeast hnon h2 fun ℓ hℓ ↦ ?_
    rw [mem_validLinearRes_iff, Fin.sum_univ_two] at hℓ
    have hnot1 : (ℓ.val : ℕ) ≠ 1 := fun h1 ↦ by
      have h1' : (ℓ.val : ℤ) = 1 := by exact_mod_cast h1
      have ha0 : (a 0 : ℤ) = 1 := rfl; have ha1 : (a 1 : ℤ) = 1 := rfl
      rw [ha0, ha1, h1'] at hℓ; norm_num at hℓ
    exact (PNat.coe_le_coe _ _).mp (by have := ℓ.val.pos; change 2 ≤ (ℓ.val : ℕ); omega)
  rw [hmin]; rfl

/-- Joint non-vacuity witness for `gallaiRadoNumber_shiftEq_linearSumDistinctEq`:
`GR_2(y = x + 2 : y = x_1 + x_2, x_1 ≠ x_2) = 6`. -/
theorem witness_linearSumDistinctEq_schur :
    HasGallaiRadoNumber 2 (shiftEq 2) (linearSumDistinctEq ![(1 : ℕ+), 1] 0) ∧
      gallaiRadoNumber 2 (shiftEq 2) (linearSumDistinctEq ![(1 : ℕ+), 1] 0) = 6 := by
  obtain ⟨hnon, hmin_val⟩ := schur_minValidLinearRes
  have hanti : Antitone (![(1 : ℕ+), 1] : Fin 2 → ℕ+) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have h := gallaiRadoNumber_shiftEq_linearSumDistinctEq (by decide : 1 ≤ 2) le_rfl
    ![(1 : ℕ+), 1] hanti hnon (Or.inl le_rfl)
  refine ⟨h.1, ?_⟩
  rw [h.2, hmin_val, Fin.sum_univ_two]; decide

/-- Joint non-vacuity witness for linear nonexistence: `validLinearRes ![3] 2 1 = ∅` and
`GR_2(y = x + 2 : y = 3 x_1 + 1)` does not exist. -/
theorem witness_not_hasGallaiRadoNumber_linearSumEq :
    validLinearRes ![(3 : ℕ+)] 2 1 = ∅ ∧
      ¬ HasGallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(3 : ℕ+)] 1) := by
  have hempty : validLinearRes ![(3 : ℕ+)] 2 1 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ ?_
    rw [mem_validLinearRes_iff, Fin.sum_univ_one] at hℓ
    have hval : (ℓ.val : ℕ) = 1 ∨ (ℓ.val : ℕ) = 2 := by have := ℓ.val.pos; have := ℓ.le; omega
    rcases hval with h1 | h2
    · have hz : (ℓ.val : ℤ) = 1 := by exact_mod_cast h1
      change (2 : ℤ) ∣ (((![(3 : ℕ+)] 0 : ℕ+) : ℕ) : ℤ) * (ℓ.val : ℤ) + 1 - (ℓ.val : ℤ) at hℓ
      rw [hz] at hℓ; revert hℓ; decide
    · have hz : (ℓ.val : ℤ) = 2 := by exact_mod_cast h2
      change (2 : ℤ) ∣ (((![(3 : ℕ+)] 0 : ℕ+) : ℕ) : ℤ) * (ℓ.val : ℤ) + 1 - (ℓ.val : ℤ) at hℓ
      rw [hz] at hℓ; revert hℓ; decide
  exact ⟨hempty, not_hasGallaiRadoNumber_shiftEq_linearSumEq le_rfl ![(3 : ℕ+)] hempty⟩

/-- Literal refutation on the Schur-type instance `t = 2`, `a = ![1, 1]`, `b = 2`, `c = 0`:
`λ_min = 2`, the paper's formula equals `6`, yet `GR_2(y = x + 2 : y = x_1 + x_2) = 4 ≠ 6`. -/
theorem refute_linearSumEq_formula_schur :
    ∃ hnon : (validLinearRes ![(1 : ℕ+), 1] 2 0).Nonempty,
      ((minValidLinearRes ![(1 : ℕ+), 1] 2 0 hnon).val : ℕ) = 2 ∧
      (∑ i : Fin 2,
        (((minValidLinearRes ![(1 : ℕ+), 1] 2 0 hnon).val : ℕ) + i.1 * 2) *
          ((![(1 : ℕ+), 1] i : ℕ+) : ℕ) + 0) = 6 ∧
      HasGallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(1 : ℕ+), 1] 0) ∧
      gallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(1 : ℕ+), 1] 0) = 4 ∧
      gallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(1 : ℕ+), 1] 0) ≠
        (∑ i : Fin 2,
          (((minValidLinearRes ![(1 : ℕ+), 1] 2 0 hnon).val : ℕ) + i.1 * 2) *
            ((![(1 : ℕ+), 1] i : ℕ+) : ℕ) + 0) := by
  obtain ⟨hnon, hmin_val⟩ := schur_minValidLinearRes
  let a : Fin 2 → ℕ+ := ![(1 : ℕ+), 1]
  have hpaper : (∑ i : Fin 2,
      (((minValidLinearRes a 2 0 hnon).val : ℕ) + i.1 * 2) * (a i : ℕ) + 0) = 6 := by
    rw [hmin_val, Fin.sum_univ_two]; decide
  have htrue := gallaiRadoNumber_shiftEq_linearSumEq (by decide : 1 ≤ 2) le_rfl a hnon
  have hgr_eq : gallaiRadoNumber 2 (shiftEq 2) (linearSumEq a 0) = 4 := by
    rw [htrue.2, hmin_val, Fin.sum_univ_two]; decide
  exact ⟨hnon, hmin_val, hpaper, htrue.1, hgr_eq, by rw [hgr_eq, hpaper]; decide⟩

/-- Literal refutation on the identity instance `t = 1`, `a = ![1]`, `b = 2`, `c = 0`:
`λ_min = 1`, the paper's formula equals `1`, yet `GR_2(y = x + 2 : y = x) = 2 ≠ 1`. -/
theorem refute_linearSumEq_formula_id :
    ∃ hnon : (validLinearRes ![(1 : ℕ+)] 2 0).Nonempty,
      ((minValidLinearRes ![(1 : ℕ+)] 2 0 hnon).val : ℕ) = 1 ∧
      (∑ i : Fin 1,
        (((minValidLinearRes ![(1 : ℕ+)] 2 0 hnon).val : ℕ) + i.1 * 2) *
          ((![(1 : ℕ+)] i : ℕ+) : ℕ) + 0) = 1 ∧
      HasGallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(1 : ℕ+)] 0) ∧
      gallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(1 : ℕ+)] 0) = 2 ∧
      gallaiRadoNumber 2 (shiftEq 2) (linearSumEq ![(1 : ℕ+)] 0) ≠
        (∑ i : Fin 1,
          (((minValidLinearRes ![(1 : ℕ+)] 2 0 hnon).val : ℕ) + i.1 * 2) *
            ((![(1 : ℕ+)] i : ℕ+) : ℕ) + 0) := by
  let a : Fin 1 → ℕ+ := ![(1 : ℕ+)]
  let res1 : IccOne 2 := ⟨⟨1, Nat.one_pos⟩, by change 1 ≤ 2; decide⟩
  have h1 : res1 ∈ validLinearRes a 2 0 := by rw [mem_validLinearRes_iff, Fin.sum_univ_one]; decide
  have hnon : (validLinearRes a 2 0).Nonempty := ⟨res1, h1⟩
  have hmin_val : ((minValidLinearRes a 2 0 hnon).val : ℕ) = 1 := by
    rw [minValidLinearRes_eq_of_isLeast hnon h1 fun ℓ _ ↦ ℓ.val.pos]; rfl
  have hpaper : (∑ i : Fin 1,
      (((minValidLinearRes a 2 0 hnon).val : ℕ) + i.1 * 2) * (a i : ℕ) + 0) = 1 := by
    rw [hmin_val, Fin.sum_univ_one]; decide
  have htrue := gallaiRadoNumber_shiftEq_linearSumEq le_rfl le_rfl a hnon
  have hgr_eq : gallaiRadoNumber 2 (shiftEq 2) (linearSumEq a 0) = 2 := by
    rw [htrue.2, hmin_val, Fin.sum_univ_one]; decide
  exact ⟨hnon, hmin_val, hpaper, htrue.1, hgr_eq, by rw [hgr_eq, hpaper]; decide⟩

/-- General refutation for all `t ≥ 2`, `a : Fin t → ℕ+`, `b ≥ 2`, `c : ℕ`: whenever
`validLinearRes a b c` is nonempty, `GR_b(y = x + b : y = ∑ a_i x_i + c)` is strictly smaller
than the paper's formula `∑ i, (ℓ_min + i * b) * a_i + c`. -/
theorem gallaiRadoNumber_linearSumEq_lt_paper_formula {t b c : ℕ} (ht : 2 ≤ t) (hb : 2 ≤ b)
    (a : Fin t → ℕ+) (hnon : (validLinearRes a b c).Nonempty) :
    gallaiRadoNumber b (shiftEq b) (linearSumEq a c) <
      ∑ i : Fin t, (((minValidLinearRes a b c hnon).val : ℕ) + i.1 * b) * (a i : ℕ) + c := by
  rw [(gallaiRadoNumber_shiftEq_linearSumEq (by omega) hb a hnon).2]
  have hsplit : ∑ i : Fin t, (((minValidLinearRes a b c hnon).val : ℕ) + i.1 * b) * (a i : ℕ) =
      ((minValidLinearRes a b c hnon).val : ℕ) * (∑ i : Fin t, (a i : ℕ)) +
        ∑ i : Fin t, i.1 * b * (a i : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htail : b ≤ ∑ i : Fin t, i.1 * b * (a i : ℕ) :=
    le_trans (by simpa using Nat.mul_le_mul_left b (a ⟨1, ht⟩).pos :
        b ≤ 1 * b * (a ⟨1, ht⟩ : ℕ))
      (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (i.1 * b * (a i : ℕ)))
        (Finset.mem_univ (⟨1, ht⟩ : Fin t)))
  have hS : 1 ≤ ∑ i : Fin t, (a i : ℕ) :=
    le_trans (a ⟨0, by omega⟩).pos (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i : ℕ))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin t)))
  have hmain : 1 ≤ ((minValidLinearRes a b c hnon).val : ℕ) * (∑ i : Fin t, (a i : ℕ)) + c :=
    Nat.le_add_right_of_le (Nat.mul_pos (minValidLinearRes a b c hnon).val.pos hS)
  rw [hsplit]
  exact max_lt (by omega) (by omega)

end MultivariateLinear

end Papers.arxiv_2311_11005
