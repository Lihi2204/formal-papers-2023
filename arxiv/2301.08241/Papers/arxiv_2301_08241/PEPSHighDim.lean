module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v1), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.PEPS

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Higher-Dimensional PEPS Injectivity Index: Generic Upper Bound and Logarithmic Lower Bound

This module formalizes the higher-dimensional PEPS results in Section 5.2 (Corollary 3 and Remark 1)
of Yifan Jia and Ángela Capel, *A generic quantum Wielandt's inequality* (`arXiv:2301.08241v1`),
proved under standard Lean axioms:

- `PEPSMDTensor`, `pepsHyperCubeContract`, `pepsHyperCubeGamma`, `IsNormalPEPSMD`,
  `pepsInjectivityIndexMD`: `m`-dimensional translation-invariant PEPS tensors on an `L^m`
  hypercube, boundary-to-bulk contraction `Γ_{L,m}`, normality, and injectivity index `i(A)`.
- `stringBondTensorMD`, `pepsHyperCubeContract_stringBond_embedCubeGrid`,
  `injective_pepsHyperCubeGamma_stringBond`: `m`-dimensional string-bond PEPS tensor built from `m`
  directional matrix tuples (`d ^ m ≤ g`) and injectivity whenever every directional tuple spans
  `Matrix (Fin n) (Fin n) ℂ` at length `L`.
- `generic_pepsInjectivityIndexMD_le`, `generic_pepsInjectivityIndexMD_le_two_mul_clog`:
  Corollary 3, proving that for `1 ≤ m`, `2 ^ m ≤ g`, and `1 ≤ n`, almost all
  `A : PEPSMDTensor m g n` are normal with `i(A) ≤ max 1 (2 * Nat.clog ⌊g^{1/m}⌋ n)` (and
  `≤ 2 * Nat.clog ⌊g^{1/m}⌋ n` for `2 ≤ n`).
- `pepsHyperCubeGamma_injective_card_le`, `pepsInjectivityIndexMD_ge_log`,
  `pepsInjectivityIndexMD_ge_log_of_normal`: Remark 1 dimension-counting lower bound
  `2 * m * Real.logb g n ≤ i(A)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open MeasureTheory

section HigherDimPEPS

/-- An `m`-dimensional translation-invariant PEPS tensor `A k legs : ℂ` with physical dimension
`g` (`k : Fin g`) and `2 * m` virtual legs (`Fin m → Fin 2 → Fin n`). -/
abbrev PEPSMDTensor (m g n : ℕ) : Type :=
  Fin g → (Fin m → Fin 2 → Fin n) → ℂ

/-- Boundary virtual leg assignments on the `2 * m` faces of an `L^m` hypercube. -/
abbrev CubeBdryIdx (m n L : ℕ) : Type :=
  (μ : Fin m) → Fin 2 → ({ν : Fin m // ν ≠ μ} → Fin L) → Fin n

/-- Internal and boundary bond assignments along all `m` directions of an `L^m` hypercube. -/
abbrev CubeBondCfg (m n L : ℕ) : Type :=
  (μ : Fin m) → Fin (L + 1) → ({ν : Fin m // ν ≠ μ} → Fin L) → Fin n

/-- Projects a hypercube site `x : Fin m → Fin L` to the transverse coordinates orthogonal to
`μ`. -/
def projCubeCoord {m L : ℕ} (x : Fin m → Fin L) (μ : Fin m) : {ν : Fin m // ν ≠ μ} → Fin L :=
  fun ν ↦ x ν.1

/-- Inserts coordinate `t : Fin L` at direction `μ` into transverse coordinates `y`. -/
def insertCubeCoord {m L : ℕ} (μ : Fin m) (y : {ν : Fin m // ν ≠ μ} → Fin L) (t : Fin L) :
    Fin m → Fin L :=
  fun ν ↦ if h : ν = μ then t else y ⟨ν, h⟩

/-- Boundary-to-bulk contraction kernel on an `m`-dimensional hypercube of side length `L`. -/
def pepsHyperCubeContract {m g n L : ℕ} (A : PEPSMDTensor m g n)
    (b : CubeBdryIdx m n L) (σ : (Fin m → Fin L) → Fin g) : ℂ :=
  ∑ e : CubeBondCfg m n L,
    if ∀ (μ : Fin m) (y : {ν : Fin m // ν ≠ μ} → Fin L),
        e μ 0 y = b μ 0 y ∧ e μ (Fin.last L) y = b μ 1 y then
      ∏ x : Fin m → Fin L,
        A (σ x) (fun μ s ↦
          if s = 0 then e μ (x μ).castSucc (projCubeCoord x μ)
          else e μ (x μ).succ (projCubeCoord x μ))
    else 0

/-- The `m`-dimensional hypercube boundary-to-bulk linear map
`Γ_{L, m} : (ℂ^n)^{⊗ 2 m L^{m-1}} → (ℂ^g)^{⊗ L^m}`. -/
def pepsHyperCubeGamma {m g n L : ℕ} (A : PEPSMDTensor m g n) :
    (CubeBdryIdx m n L → ℂ) →ₗ[ℂ] (((Fin m → Fin L) → Fin g) → ℂ) where
  toFun X σ := ∑ b : CubeBdryIdx m n L, X b * pepsHyperCubeContract A b σ
  map_add' X Y := by ext σ; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext σ; simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
theorem pepsHyperCubeGamma_apply {m g n L : ℕ} (A : PEPSMDTensor m g n)
    (X : CubeBdryIdx m n L → ℂ) (σ : (Fin m → Fin L) → Fin g) :
    pepsHyperCubeGamma A X σ = ∑ b, X b * pepsHyperCubeContract A b σ := rfl

/-- An `m`-dimensional PEPS tensor `A` is *normal* if `pepsHyperCubeGamma (L := L) A` is
injective for some `L ≥ 1`. -/
def IsNormalPEPSMD {m g n : ℕ} (A : PEPSMDTensor m g n) : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ Function.Injective (pepsHyperCubeGamma (L := L) A)

/-- The *injectivity index* `i(A)` of an `m`-dimensional PEPS tensor `A`: the least `L ≥ 1` such
that `pepsHyperCubeGamma (L := L) A` is injective (defaulting to `0` when `¬ IsNormalPEPSMD A`). -/
def pepsInjectivityIndexMD {m g n : ℕ} (A : PEPSMDTensor m g n) : ℕ :=
  sInf {L : ℕ | 1 ≤ L ∧ Function.Injective (pepsHyperCubeGamma (L := L) A)}

theorem IsNormalPEPSMD.injective_pepsInjectivityIndexMD {m g n : ℕ} {A : PEPSMDTensor m g n}
    (hA : IsNormalPEPSMD A) :
    1 ≤ pepsInjectivityIndexMD A ∧
      Function.Injective (pepsHyperCubeGamma (L := pepsInjectivityIndexMD A) A) := by
  rcases hA with ⟨L₀, h1, h2⟩
  exact Nat.sInf_mem (s := {L : ℕ | 1 ≤ L ∧ Function.Injective (pepsHyperCubeGamma (L := L) A)})
    ⟨L₀, h1, h2⟩

theorem pepsInjectivityIndexMD_le {m g n L : ℕ} {A : PEPSMDTensor m g n}
    (hL : 1 ≤ L) (hinj : Function.Injective (pepsHyperCubeGamma (L := L) A)) :
    IsNormalPEPSMD A ∧ pepsInjectivityIndexMD A ≤ L :=
  ⟨⟨L, hL, hinj⟩, Nat.sInf_le ⟨hL, hinj⟩⟩

theorem sum_digits_lt_pow {m d : ℕ} (a : Fin m → ℕ) (ha : ∀ μ : Fin m, a μ < d) :
    ∑ μ : Fin m, a μ * d ^ μ.1 < d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    have h1 := ih (fun μ ↦ a μ.castSucc) (fun μ ↦ ha μ.castSucc)
    have h2 : a (Fin.last m) + 1 ≤ d := ha (Fin.last m)
    have h3 : (a (Fin.last m) + 1) * d ^ m ≤ d * d ^ m := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ']; omega

theorem sum_digits_div_mod {m d : ℕ} (a : Fin m → ℕ) (ha : ∀ μ : Fin m, a μ < d) (ν : Fin m) :
    ((∑ μ : Fin m, a μ * d ^ μ.1) / d ^ ν.1) % d = a ν := by
  induction m with
  | zero => exact Fin.elim0 ν
  | succ m ih =>
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (ha ν)
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    refine Fin.lastCases ?_ (fun ν' ↦ ?_) ν
    · rw [Fin.val_last, Nat.add_mul_div_right _ _ (pow_pos hd0 m),
        Nat.div_eq_of_lt (sum_digits_lt_pow (fun μ ↦ a μ.castSucc) (fun μ ↦ ha μ.castSucc)),
        zero_add, Nat.mod_eq_of_lt (ha (Fin.last m))]
    · rw [Fin.val_castSucc]
      have hm_eq : m = ν'.1 + ((m - 1 - ν'.1) + 1) := by omega
      have hterm : a (Fin.last m) * d ^ m =
          (a (Fin.last m) * d ^ (m - 1 - ν'.1) * d) * d ^ ν'.1 := by
        have hp : d ^ m = d ^ (ν'.1 + ((m - 1 - ν'.1) + 1)) := by congr 1
        rw [hp, pow_add, pow_succ]; ring
      rw [hterm, Nat.add_mul_div_right _ _ (pow_pos hd0 _), Nat.add_mul_mod_self_right]
      exact ih (fun μ ↦ a μ.castSucc) (fun μ ↦ ha μ.castSucc) ν'

/-- The `m`-dimensional string-bond PEPS tensor built from `m` families `B μ` (`d ^ m ≤ g`): for
`k < d ^ m`, sets `A k legs = ∏ μ : Fin m, B μ (digit_μ k) (legs μ 0) (legs μ 1)`, and `0` for
`k ≥ d ^ m`. -/
def stringBondTensorMD {m g n d : ℕ}
    (B : Fin m → Fin d → Matrix (Fin n) (Fin n) ℂ) : PEPSMDTensor m g n :=
  fun k legs ↦
    if hk : k.1 < d ^ m then
      ∏ μ : Fin m,
        let hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
          have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by subst hm; exact Fin.elim0 μ
          simp [h0, Nat.zero_pow hm0] at hk
        let dig : Fin d := ⟨(k.1 / d ^ μ.1) % d, Nat.mod_lt _ hd0⟩
        B μ dig (legs μ 0) (legs μ 1)
    else 0

/-- Embeds an `m`-tuple of `d`-ary hypercube grids into the active `d ^ m` states of `Fin g`. -/
def embedCubeGrid {m g d L : ℕ} (hd : d ^ m ≤ g)
    (w : Fin m → (Fin m → Fin L) → Fin d) : (Fin m → Fin L) → Fin g :=
  fun x ↦ ⟨∑ μ : Fin m, (w μ x).1 * d ^ μ.1,
    lt_of_lt_of_le (sum_digits_lt_pow (fun μ ↦ (w μ x).1) (fun μ ↦ (w μ x).2)) hd⟩

private lemma stringBondTensorMD_embedCubeGrid {m g n d L : ℕ}
    (B : Fin m → Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : d ^ m ≤ g)
    (w : Fin m → (Fin m → Fin L) → Fin d) (x : Fin m → Fin L)
    (legs : Fin m → Fin 2 → Fin n) :
    stringBondTensorMD B (embedCubeGrid hd w x) legs =
      ∏ μ : Fin m, B μ (w μ x) (legs μ 0) (legs μ 1) := by
  have hk : (embedCubeGrid hd w x).1 < d ^ m :=
    sum_digits_lt_pow (fun μ ↦ (w μ x).1) (fun μ ↦ (w μ x).2)
  dsimp [stringBondTensorMD]; rw [dite_eq_left hk]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (w μ x).2
  have hdig : (⟨((embedCubeGrid hd w x).1 / d ^ μ.1) % d, Nat.mod_lt _ hd0⟩ : Fin d) =
      w μ x :=
    Fin.ext (sum_digits_div_mod (fun ν ↦ (w ν x).1) (fun ν ↦ (w ν x).2) μ)
  rw [hdig]

/-- Exact tensor factorization of the `m`-dimensional string-bond hypercube contraction into
1D line word products across all `m` directions and transverse fibers. -/
theorem pepsHyperCubeContract_stringBond_embedCubeGrid {m g n d L : ℕ}
    (B : Fin m → Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : d ^ m ≤ g)
    (b : CubeBdryIdx m n L) (w : Fin m → (Fin m → Fin L) → Fin d) :
    pepsHyperCubeContract (stringBondTensorMD B) b (embedCubeGrid hd w) =
      ∏ μ : Fin m, ∏ y : {ν : Fin m // ν ≠ μ} → Fin L,
        wordProd (B μ) (fun t : Fin L ↦ w μ (insertCubeCoord μ y t)) (b μ 0 y) (b μ 1 y) := by
  classical
  dsimp [pepsHyperCubeContract]
  simp_rw [stringBondTensorMD_embedCubeGrid]
  have hterm : ∀ e : CubeBondCfg m n L,
      (if ∀ (μ : Fin m) (y : {ν : Fin m // ν ≠ μ} → Fin L),
          e μ 0 y = b μ 0 y ∧ e μ (Fin.last L) y = b μ 1 y then
        ∏ x : Fin m → Fin L, ∏ μ : Fin m,
          B μ (w μ x) (e μ (x μ).castSucc (projCubeCoord x μ)) (e μ (x μ).succ (projCubeCoord x μ))
      else 0) =
      ∏ μ : Fin m, ∏ y : {ν : Fin m // ν ≠ μ} → Fin L,
        if e μ 0 y = b μ 0 y ∧ e μ (Fin.last L) y = b μ 1 y then
          ∏ t : Fin L,
            B μ (w μ (insertCubeCoord μ y t)) (e μ t.castSucc y) (e μ t.succ y)
        else 0 := by
    intro e
    by_cases h1 : ∀ (μ : Fin m) (y : {ν : Fin m // ν ≠ μ} → Fin L),
        e μ 0 y = b μ 0 y ∧ e μ (Fin.last L) y = b μ 1 y
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), Finset.prod_comm]
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      have hfib : (∏ x : Fin m → Fin L,
          B μ (w μ x) (e μ (x μ).castSucc (projCubeCoord x μ))
            (e μ (x μ).succ (projCubeCoord x μ))) =
          ∏ y : {ν : Fin m // ν ≠ μ} → Fin L, ∏ t : Fin L,
            B μ (w μ (insertCubeCoord μ y t)) (e μ t.castSucc y) (e μ t.succ y) := by
        let eCoord : ({ν : Fin m // ν ≠ μ} → Fin L) × Fin L ≃ (Fin m → Fin L) :=
          { toFun := fun p ↦ insertCubeCoord μ p.1 p.2
            invFun := fun x ↦ (projCubeCoord x μ, x μ)
            left_inv := fun p ↦ Prod.ext
              (funext fun ν ↦ by dsimp [projCubeCoord, insertCubeCoord]; exact dite_eq_right ν.2)
              (by dsimp [insertCubeCoord]; exact dite_eq_left rfl)
            right_inv := fun x ↦ funext fun ν ↦ by
              dsimp [insertCubeCoord, projCubeCoord]; split_ifs with h <;> simp_all }
        rw [← Equiv.prod_comp eCoord, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun y _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
        have hproj : projCubeCoord (insertCubeCoord μ y t) μ = y := funext fun ν ↦ by
          dsimp [projCubeCoord, insertCubeCoord]; exact dite_eq_right ν.2
        have hself : insertCubeCoord μ y t μ = t := by
          dsimp [insertCubeCoord]; exact dite_eq_left rfl
        simp [eCoord, hproj, hself]
      rw [hfib]
      exact Finset.prod_congr rfl fun y _ ↦
        (ite_eq_left_iff.mpr fun hn ↦ absurd (h1 μ y) hn).symm
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h1)]
      rw [not_forall] at h1; rcases h1 with ⟨μ₀, h1'⟩
      rw [not_forall] at h1'; rcases h1' with ⟨y₀, hne⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ μ₀) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ y₀) ?_
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
  refine (Finset.sum_congr rfl fun e _ ↦ hterm e).trans ?_
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun μ ↦ (Equiv.piComm fun _ _ ↦ Fin n).symm)]
  refine (Fintype.prod_sum
    fun (μ : Fin m) (slice : ({ν : Fin m // ν ≠ μ} → Fin L) → Fin (L + 1) → Fin n) ↦
      ∏ y : {ν : Fin m // ν ≠ μ} → Fin L,
        if slice y 0 = b μ 0 y ∧ slice y (Fin.last L) = b μ 1 y then
          ∏ t : Fin L, B μ (w μ (insertCubeCoord μ y t)) (slice y t.castSucc) (slice y t.succ)
        else 0).symm.trans ?_
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  refine (Fintype.prod_sum
    fun (y : {ν : Fin m // ν ≠ μ} → Fin L) (line : Fin (L + 1) → Fin n) ↦
      if line 0 = b μ 0 y ∧ line (Fin.last L) = b μ 1 y then
        ∏ t : Fin L, B μ (w μ (insertCubeCoord μ y t)) (line t.castSucc) (line t.succ)
      else 0).symm.trans ?_
  exact Finset.prod_congr rfl fun y _ ↦
    lineContraction_eq_wordProd (B μ) (fun t ↦ w μ (insertCubeCoord μ y t)) (b μ 0 y) (b μ 1 y)

/-- Injectivity of `pepsHyperCubeGamma` for an `m`-dimensional string-bond tensor when every
directional matrix family `B μ` spans `Matrix (Fin n) (Fin n) ℂ` at length `L`. -/
theorem injective_pepsHyperCubeGamma_stringBond {m g n d L : ℕ}
    {B : Fin m → Fin d → Matrix (Fin n) (Fin n) ℂ} (hd : d ^ m ≤ g)
    (hB : ∀ μ : Fin m, wordSpan (B μ) L = ⊤) :
    Function.Injective (pepsHyperCubeGamma (g := g) (L := L) (stringBondTensorMD (g := g) B)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro X hX; rw [LinearMap.mem_ker] at hX; ext b₀
  let LineIdx := (μ : Fin m) × ({ν : Fin m // ν ≠ μ} → Fin L)
  let P : (LineIdx → Matrix (Fin n) (Fin n) ℂ) → ℂ := fun M ↦
    ∑ b : CubeBdryIdx m n L, X b * ∏ k : LineIdx, M k (b k.1 0 k.2) (b k.1 1 k.2)
  have hP0 := multilinear_word_vanish (B := fun k : LineIdx ↦ B k.1)
    (fun k ↦ hB k.1) P
    (fun w ↦ by
      have h0 := congr_fun hX (embedCubeGrid hd fun μ x ↦ w ⟨μ, projCubeCoord x μ⟩ (x μ))
      rw [pepsHyperCubeGamma_apply] at h0
      simp_rw [pepsHyperCubeContract_stringBond_embedCubeGrid] at h0
      convert h0 using 1
      dsimp [P]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1; rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
      have harg : (fun t : Fin L ↦
          w ⟨μ, projCubeCoord (insertCubeCoord μ y t) μ⟩ (insertCubeCoord μ y t μ)) = w ⟨μ, y⟩ := by
        ext t
        have hp : projCubeCoord (insertCubeCoord μ y t) μ = y := funext fun ν ↦ by
          dsimp [projCubeCoord, insertCubeCoord]; exact dite_eq_right ν.2
        have hs : insertCubeCoord μ y t μ = t := by
          dsimp [insertCubeCoord]; exact dite_eq_left rfl
        rw [hp, hs]
      rw [harg])
    (fun k₀ M S c hsum ↦ by
      dsimp [P]
      have hterm : ∀ b : CubeBdryIdx m n L,
          X b * (∏ k : LineIdx, M k (b k.1 0 k.2) (b k.1 1 k.2)) =
          ∑ u ∈ S, c u * (X b *
            ∏ k : LineIdx, Function.update M k₀ (wordProd (B k₀.1) u) k
              (b k.1 0 k.2) (b k.1 1 k.2)) := by
        intro b
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k : LineIdx ↦ M k (b k.1 0 k.2) (b k.1 1 k.2)) (Finset.mem_univ k₀)]
        have hk : M k₀ (b k₀.1 0 k₀.2) (b k₀.1 1 k₀.2) =
            ∑ u ∈ S, c u * wordProd (B k₀.1) u (b k₀.1 0 k₀.2) (b k₀.1 1 k₀.2) := by
          rw [← hsum]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hk, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k : LineIdx ↦ Function.update M k₀ (wordProd (B k₀.1) u) k
            (b k.1 0 k.2) (b k.1 1 k.2)) (Finset.mem_univ k₀), Function.update_self]
        have herase : (∏ k ∈ Finset.univ.erase k₀,
            Function.update M k₀ (wordProd (B k₀.1) u) k (b k.1 0 k.2) (b k.1 1 k.2)) =
            ∏ k ∈ Finset.univ.erase k₀, M k (b k.1 0 k.2) (b k.1 1 k.2) :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [herase]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm)
    (fun k : LineIdx ↦ (b₀ k.1 0 k.2, b₀ k.1 1 k.2))
  have heval : P (fun k : LineIdx ↦ Matrix.single (b₀ k.1 0 k.2) (b₀ k.1 1 k.2) 1) = X b₀ := by
    dsimp [P]; rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb
      have hex : ∃ k : LineIdx, ¬ (b k.1 0 k.2 = b₀ k.1 0 k.2 ∧ b k.1 1 k.2 = b₀ k.1 1 k.2) := by
        by_contra hall; push Not at hall; apply hb
        refine funext fun μ ↦ funext fun s ↦ funext fun y ↦ ?_
        fin_cases s
        · exact (hall ⟨μ, y⟩).1
        · exact (hall ⟨μ, y⟩).2
      rcases hex with ⟨k₀, hk₀⟩
      have hzero : Matrix.single (b₀ k₀.1 0 k₀.2) (b₀ k₀.1 1 k₀.2) (1 : ℂ)
          (b k₀.1 0 k₀.2) (b k₀.1 1 k₀.2) = 0 := by
        simp only [Matrix.single_apply, ite_eq_right_iff]
        intro h; exact absurd ⟨h.1.symm, h.2.symm⟩ hk₀
      exact mul_eq_zero_of_right (X b) (Finset.prod_eq_zero
        (f := fun k : LineIdx ↦
          Matrix.single (b₀ k.1 0 k.2) (b₀ k.1 1 k.2) (1 : ℂ) (b k.1 0 k.2) (b k.1 1 k.2))
        (Finset.mem_univ k₀) hzero)
    · intro h; exact absurd (Finset.mem_univ b₀) h
  rwa [heval] at hP0

/-- The integer `m`-th root `⌊g^{1/m}⌋` defined as the largest `d : ℕ` with `d ^ m ≤ g`. -/
def natRoot (m g : ℕ) : ℕ :=
  sSup {d : ℕ | d ^ m ≤ g}

theorem natRoot_pow_le {m g : ℕ} (hm : 1 ≤ m) : (natRoot m g) ^ m ≤ g := by
  have hne : {d : ℕ | d ^ m ≤ g}.Nonempty := ⟨0, by simp [Nat.zero_pow (by omega : 0 < m)]⟩
  have hbdd : BddAbove {d : ℕ | d ^ m ≤ g} := ⟨g + 1, fun d hd ↦ by
    have h1 : d ≤ g := le_trans (Nat.le_self_pow (by omega) d) hd; omega⟩
  exact Nat.sSup_mem hne hbdd

theorem two_le_natRoot {m g : ℕ} (hm : 1 ≤ m) (hg : 2 ^ m ≤ g) : 2 ≤ natRoot m g := by
  have hbdd : BddAbove {d : ℕ | d ^ m ≤ g} := ⟨g + 1, fun d hd ↦ by
    have h1 : d ≤ g := le_trans (Nat.le_self_pow (by omega) d) hd; omega⟩
  exact le_csSup hbdd hg

/-- The `ℂ`-linear equivalence flattening `PEPSMDTensor m g n` into its coordinate vector. -/
def pepsMDCoordEquiv (m g n : ℕ) :
    PEPSMDTensor m g n ≃ₗ[ℂ] (Fin g × (Fin m → Fin 2 → Fin n) → ℂ) where
  toFun A p := A p.1 p.2
  invFun x k legs := x (k, legs)
  left_inv A := by ext k legs; rfl
  right_inv x := by ext ⟨k, legs⟩; rfl
  map_add' A B := by ext ⟨k, legs⟩; rfl
  map_smul' c A := by ext ⟨k, legs⟩; rfl

/-- Flattening `PEPSMDTensor m g n` into coordinates preserves product Lebesgue measure. -/
theorem volume_preserving_pepsMDCoordEquiv (m g n : ℕ) :
    MeasurePreserving (pepsMDCoordEquiv m g n) volume volume := by
  let c₁ := MeasurableEquiv.piCurry (fun (_ : Fin g) (_ : Fin m → Fin 2 → Fin n) ↦ ℂ)
  have h₁ : MeasurePreserving c₁.symm volume volume := by
    simpa [volume_pi] using
      (TauCeti.measurePreserving_piCurry
        (fun (_ : Fin g) (_ : Fin m → Fin 2 → Fin n) ↦ (volume : Measure ℂ))).symm c₁
  let eIdx : (Fin g × (Fin m → Fin 2 → Fin n)) ≃ Σ _ : Fin g, (Fin m → Fin 2 → Fin n) :=
    { toFun := fun q ↦ ⟨q.1, q.2⟩, invFun := fun s ↦ (s.1, s.2),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let reIdx := MeasurableEquiv.piCongrLeft
    (fun _ : Σ _ : Fin g, (Fin m → Fin 2 → Fin n) ↦ ℂ) eIdx
  have h₂ : MeasurePreserving reIdx.symm volume volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : Σ _ : Fin g, (Fin m → Fin 2 → Fin n) ↦ ℂ) eIdx).symm reIdx
  have hcomp := h₂.comp h₁
  have heq : ⇑reIdx.symm ∘ ⇑c₁.symm = ⇑(pepsMDCoordEquiv m g n) := by
    funext A ⟨k, legs⟩; rfl
  rwa [heq] at hcomp

/-- Generic higher-dimensional PEPS injectivity index upper bound (`arXiv:2301.08241v1`):
for `1 ≤ m`, `2 ^ m ≤ g`, and `1 ≤ n`, letting `d = natRoot m g` (`⌊g^{1/m}⌋`), outside a
Lebesgue-null set of `A : PEPSMDTensor m g n`, `A` is normal and its injectivity index satisfies
`pepsInjectivityIndexMD A ≤ max 1 (2 * Nat.clog d n)`. -/
theorem generic_pepsInjectivityIndexMD_le {m g n : ℕ} (hm : 1 ≤ m) (hg : 2 ^ m ≤ g) (hn : 1 ≤ n) :
    volume
      {A : PEPSMDTensor m g n |
        ¬ IsNormalPEPSMD A ∨
          max 1 (2 * Nat.clog (natRoot m g) n) < pepsInjectivityIndexMD A} = 0 := by
  classical
  set d := natRoot m g
  set L := max 1 (2 * Nat.clog d n)
  have hd2 : 2 ≤ d := two_le_natRoot hm hg
  have hdm : d ^ m ≤ g := natRoot_pow_le hm
  have hL_ge : 2 * Nat.clog d n ≤ L := le_max_right _ _
  have hL_one : 1 ≤ L := le_max_left _ _
  obtain ⟨B₀, hB₀⟩ := exists_spanning_tuple_of_ge hd2 hn hL_ge
  let A₀ : PEPSMDTensor m g n := stringBondTensorMD (fun _ : Fin m ↦ B₀)
  have hA₀ : Function.Injective (pepsHyperCubeGamma (L := L) A₀) :=
    injective_pepsHyperCubeGamma_stringBond hdm fun _ ↦ hB₀
  let M₀ : Matrix ((Fin m → Fin L) → Fin g) (CubeBdryIdx m n L) ℂ :=
    Matrix.of fun σ b ↦ pepsHyperCubeContract A₀ b σ
  have hM₀_inj : Function.Injective M₀.mulVec := by
    intro X₁ X₂ hX
    exact hA₀ (funext fun σ ↦ by
      simpa [M₀, pepsHyperCubeGamma_apply, Matrix.mulVec, dotProduct, mul_comm] using
        congr_fun hX σ)
  obtain ⟨cols, hdet₀⟩ := exists_row_submatrix_det_ne_zero_of_mulVec_injective hM₀_inj
  let detPoly : MvPolynomial (Fin g × (Fin m → Fin 2 → Fin n)) ℂ :=
    (Matrix.of fun b₁ b₂ ↦
      ∑ e : CubeBondCfg m n L,
        if ∀ (μ : Fin m) (y : {ν : Fin m // ν ≠ μ} → Fin L),
            e μ 0 y = b₂ μ 0 y ∧ e μ (Fin.last L) y = b₂ μ 1 y then
          ∏ x : Fin m → Fin L,
            MvPolynomial.X (cols b₁ x, fun μ s ↦
              if s = 0 then e μ (x μ).castSucc (projCubeCoord x μ)
              else e μ (x μ).succ (projCubeCoord x μ))
        else 0).det
  have haeval : ∀ A : PEPSMDTensor m g n,
      MvPolynomial.aeval (pepsMDCoordEquiv m g n A) detPoly =
        (Matrix.of fun b₁ b₂ ↦ pepsHyperCubeContract A b₂ (cols b₁)).det := by
    intro A
    let φ : MvPolynomial (Fin g × (Fin m → Fin 2 → Fin n)) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (pepsMDCoordEquiv m g n A)
    change φ detPoly = _
    dsimp [detPoly]; rw [AlgHom.map_det]; congr 1; ext b₁ b₂
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      pepsHyperCubeContract, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hb
    · simp [φ, map_prod, pepsMDCoordEquiv]
    · exact map_zero φ
  have hpoly_ne : detPoly ≠ 0 := by
    intro h0; have hev := haeval A₀; rw [h0, map_zero] at hev; exact hdet₀ hev.symm
  have hnull : volume {A : PEPSMDTensor m g n |
        MvPolynomial.aeval (pepsMDCoordEquiv m g n A) detPoly = 0} = 0 :=
    (volume_preserving_pepsMDCoordEquiv m g n).preimage_null
      (volume_setOf_mvPolynomial_aeval_eq_zero_complex hpoly_ne)
  refine measure_mono_null (fun A hA ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, haeval] at hA ⊢
  by_contra hdet
  have hinj : Function.Injective (pepsHyperCubeGamma (L := L) A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX; rw [LinearMap.mem_ker] at hX
    let N := Matrix.of fun b₁ b₂ ↦ pepsHyperCubeContract A b₂ (cols b₁)
    have hmul : N.mulVec X = 0 := by
      ext b₁; simpa [N, pepsHyperCubeGamma_apply, Matrix.mulVec, dotProduct, mul_comm] using
        congr_fun hX (cols b₁)
    by_contra hX0
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨X, hX0, hmul⟩)
  rcases pepsInjectivityIndexMD_le hL_one hinj with ⟨hnorm, hidx⟩
  rcases hA with hnot | hgt
  · exact hnot hnorm
  · exact not_lt_of_ge hidx hgt

/-- Generic higher-dimensional PEPS injectivity index upper bound for `2 ≤ n`
(`arXiv:2301.08241v1`): for `1 ≤ m`, `2 ^ m ≤ g`, and `2 ≤ n`, outside a Lebesgue-null set of
`A : PEPSMDTensor m g n`, `A` is normal and
`pepsInjectivityIndexMD A ≤ 2 * Nat.clog (natRoot m g) n`. -/
theorem generic_pepsInjectivityIndexMD_le_two_mul_clog {m g n : ℕ}
    (hm : 1 ≤ m) (hg : 2 ^ m ≤ g) (hn : 2 ≤ n) :
    volume
      {A : PEPSMDTensor m g n |
        ¬ IsNormalPEPSMD A ∨ 2 * Nat.clog (natRoot m g) n < pepsInjectivityIndexMD A} = 0 := by
  have hd2 : 2 ≤ natRoot m g := two_le_natRoot hm hg
  have hc_pos : 1 ≤ Nat.clog (natRoot m g) n := by
    by_contra h0
    have hc0 : Nat.clog (natRoot m g) n = 0 := by omega
    have hle := (Nat.clog_le_iff_le_pow (by omega : 1 < natRoot m g)).mp (le_of_eq hc0)
    simp at hle; omega
  have hmax : max 1 (2 * Nat.clog (natRoot m g) n) = 2 * Nat.clog (natRoot m g) n :=
    max_eq_right (by omega)
  simpa only [hmax] using generic_pepsInjectivityIndexMD_le hm hg (by omega : 1 ≤ n)

/-- Dimension-counting cardinality inequality in `m` dimensions (`arXiv:2301.08241v1`): if
`pepsHyperCubeGamma (L := L) A` is injective, then `n ^ (2 * m * L ^ (m - 1)) ≤ g ^ (L ^ m)`. -/
theorem pepsHyperCubeGamma_injective_card_le {m g n L : ℕ}
    {A : PEPSMDTensor m g n} (hinj : Function.Injective (pepsHyperCubeGamma (L := L) A)) :
    n ^ (2 * m * L ^ (m - 1)) ≤ g ^ (L ^ m) := by
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
  have hsub_card : ∀ μ : Fin m, Fintype.card {ν : Fin m // ν ≠ μ} = m - 1 := fun μ ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hdom : Fintype.card (CubeBdryIdx m n L) = n ^ (2 * m * L ^ (m - 1)) := by
    simp only [CubeBdryIdx, Fintype.card_pi, Fintype.card_fin, hsub_card,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hcod : Fintype.card ((Fin m → Fin L) → Fin g) = g ^ (L ^ m) := by simp [Fintype.card_fin]
  rwa [hdom, hcod] at hfin

/-- Logarithmic lower bound on injectivity index in `m` dimensions (`arXiv:2301.08241v1`): if
`1 ≤ m`, `2 ≤ g`, `2 ≤ n`, `1 ≤ L`, and `pepsHyperCubeGamma (L := L) A` is injective, then
`2 * m * Real.logb g n ≤ L`. -/
theorem pepsInjectivityIndexMD_ge_log {m g n L : ℕ} (hm : 1 ≤ m) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hL : 1 ≤ L) {A : PEPSMDTensor m g n}
    (hinj : Function.Injective (pepsHyperCubeGamma (L := L) A)) :
    2 * (m : ℝ) * Real.logb g n ≤ L := by
  have hcard := pepsHyperCubeGamma_injective_card_le hinj
  have hlogg : 0 < Real.log g := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log ((n : ℝ) ^ (2 * m * L ^ (m - 1))) ≤ Real.log ((g : ℝ) ^ (L ^ m)) :=
    Real.log_le_log (pow_pos hn_pos _) (by exact_mod_cast hcard)
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_pow] at hlog_le
  have hdiv : 2 * (m : ℝ) * (L : ℝ) ^ (m - 1) * Real.logb g n ≤ (L : ℝ) ^ m := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ hlogg]; exact hlog_le
  have hLpow : (L : ℝ) ^ m = (L : ℝ) ^ (m - 1) * (L : ℝ) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ (m - 1) := pow_pos (by exact_mod_cast (by omega : 0 < L)) _
  rw [hLpow] at hdiv
  exact le_of_mul_le_mul_left (by linarith) hL_pos

/-- Logarithmic lower bound on `pepsInjectivityIndexMD` (`arXiv:2301.08241v1`): every normal
`m`-dimensional PEPS tensor `A` (`1 ≤ m`, `2 ≤ g`, `2 ≤ n`) satisfies
`2 * m * Real.logb g n ≤ pepsInjectivityIndexMD A`. -/
theorem pepsInjectivityIndexMD_ge_log_of_normal {m g n : ℕ} (hm : 1 ≤ m) (hg : 2 ≤ g) (hn : 2 ≤ n)
    {A : PEPSMDTensor m g n} (hA : IsNormalPEPSMD A) :
    2 * (m : ℝ) * Real.logb g n ≤ pepsInjectivityIndexMD A :=
  pepsInjectivityIndexMD_ge_log hm hg hn
    hA.injective_pepsInjectivityIndexMD.1 hA.injective_pepsInjectivityIndexMD.2

/-- Unconditional non-degenerate witness for `IsNormalPEPSMD` in `m` dimensions (`1 ≤ m`,
`2 ^ m ≤ g`, `1 ≤ n`). -/
theorem exists_isNormalPEPSMD_nondegenerate {m g n : ℕ}
    (hm : 1 ≤ m) (hg : 2 ^ m ≤ g) (hn : 1 ≤ n) :
    ∃ A : PEPSMDTensor m g n,
      IsNormalPEPSMD A ∧ pepsInjectivityIndexMD A ≤ max 1 (2 * Nat.clog (natRoot m g) n) := by
  obtain ⟨B₀, hB₀⟩ := exists_spanning_tuple_of_ge (two_le_natRoot hm hg) hn (le_max_right 1 _)
  let A₀ : PEPSMDTensor m g n := stringBondTensorMD (fun _ : Fin m ↦ B₀)
  have hA₀ : Function.Injective
      (pepsHyperCubeGamma (L := max 1 (2 * Nat.clog (natRoot m g) n)) A₀) :=
    injective_pepsHyperCubeGamma_stringBond (natRoot_pow_le hm) fun _ ↦ hB₀
  exact ⟨A₀, pepsInjectivityIndexMD_le (le_max_left 1 _) hA₀⟩

end HigherDimPEPS

end Papers.arxiv_2301_08241
