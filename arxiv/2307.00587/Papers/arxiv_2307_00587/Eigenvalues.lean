module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.GarnirOperator
public import Papers.arxiv_2307_00587.PermInversions

import PaperLib.RepresentationTheory.Symmetric.GarnirPresentation
import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

/-!
# Eigenvalue Formula and Standard Tableau Setup for the Garnir Operator $\varphi$

For integers $m \le n$, this file defines the eigenvalues
$w_i = 1 - \binom{n - i}{m - i} (-1)^{m - i}$ of the Garnir operator $\varphi : V_{n,m} \to V_{n,m}$
on each irreducible Specht summand $S^{2^i 1^{n+m-2i}}$ ($0 \le i \le m$), records the $m = n - 1$
specialization (Remark 2.6) and distinctness/parity properties of $w_i$, establishes the
permutation-action coordinate formula on the initial basis vector $v_T$, and constructs the
standard Young tableau $t$ of shape $2^i 1^{n+m-2i}$ together with its row and column stabilizers.

## Main declarations

* `Papers.arxiv_2307_00587.garnirEigenvalue`: the integer eigenvalue formula
  $w_i := 1 - \binom{n - i}{m - i} (-1)^{m - i}$.
* `Papers.arxiv_2307_00587.garnirEigenvalue_pred`: specialization to $m = n - 1$
  (Remark 2.6).
* `Papers.arxiv_2307_00587.garnirEigenvalue_at_max`,
  `Papers.arxiv_2307_00587.garnirEigenvalue_self`,
  `Papers.arxiv_2307_00587.garnirEigenvalue_injective_of_lt`,
  `Papers.arxiv_2307_00587.garnirEigenvalue_cast_injective_of_lt`,
  `Papers.arxiv_2307_00587.garnirEigenvalue_eq_zero_iff_of_lt`: arithmetic properties of $w_i$.
* `Papers.arxiv_2307_00587.T0Finset`, `Papers.arxiv_2307_00587.T0Sub`,
  `Papers.arxiv_2307_00587.rhoV`, `Papers.arxiv_2307_00587.basisCoeff_rhoV_apply_vBasisVec_T0`:
  permutation action on the initial column tabloid $v_T$.
* `Papers.arxiv_2307_00587.eigTableau`,
  `Papers.arxiv_2307_00587.mem_rowSubgroup_eigTableau_iff`,
  `Papers.arxiv_2307_00587.mem_colSubgroup_eigTableau_iff`: standard Young tableau $t$ of shape
  $2^i 1^{n+m-2i}$ and its row and column stabilizers.

## Source correspondence

* `Papers.arxiv_2307_00587.garnirEigenvalue`: equation `\label{dneqn}` in `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.garnirEigenvalue_pred`: Remark 2.6 in `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.eigTableau`: tableau $t$ in the proof of Theorem `\label{eigens}`
  in `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2307_00587

open CategoryTheory TauCeti

/-! ## Eigenvalue formula $w_i$ and elementary arithmetic properties -/

/-- The eigenvalue $w_i := 1 - \binom{n - i}{m - i} (-1)^{m - i}$ of the Garnir operator
$\varphi : V_{n,m} \to V_{n,m}$ on the Specht summand $S^{2^i 1^{n+m-2i}}$. -/
def garnirEigenvalue (n m i : ℕ) : ℤ :=
  1 - (Nat.choose (n - i) (m - i) : ℤ) * (-1 : ℤ) ^ (m - i)

/-- Definitional unfolding of `garnirEigenvalue`. -/
theorem garnirEigenvalue_def (n m i : ℕ) :
    garnirEigenvalue n m i =
      1 - (Nat.choose (n - i) (m - i) : ℤ) * (-1 : ℤ) ^ (m - i) := by rfl

/-- Specialization of `garnirEigenvalue` to $m = n - 1$ for $1 \le n$ and $i \le n - 1$, yielding
$w_i = 1 - (n - i)(-1)^{n - 1 - i}$. -/
theorem garnirEigenvalue_pred (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n - 1) :
    garnirEigenvalue n (n - 1) i = 1 - (n - i : ℤ) * (-1 : ℤ) ^ (n - 1 - i) := by
  rw [garnirEigenvalue_def]
  have hsub : n - 1 - i = (n - i) - 1 := by omega
  have hpos : 1 ≤ n - i := by omega
  have hch : Nat.choose (n - i) (n - 1 - i) = n - i := by
    rw [hsub, ← Nat.choose_symm (by omega : n - i - 1 ≤ n - i), Nat.sub_sub_self hpos,
      Nat.choose_one_right]
  rw [hch, Nat.cast_sub (by omega)]

/-- At $i = m$, the eigenvalue $w_m$ vanishes. -/
@[simp]
theorem garnirEigenvalue_at_max (n m : ℕ) : garnirEigenvalue n m m = 0 := by
  simp [garnirEigenvalue_def]

/-- For $m = n$, $w_i = 0$ when $n - i$ is even and $w_i = 2$ when $n - i$ is odd. -/
theorem garnirEigenvalue_self (n i : ℕ) :
    garnirEigenvalue n n i = if Even (n - i) then 0 else 2 := by
  rw [garnirEigenvalue_def, Nat.choose_self, Nat.cast_one, one_mul]
  by_cases he : Even (n - i)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h), he.neg_one_pow, sub_self]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he),
      (Nat.not_even_iff_odd.mp he).neg_one_pow]
    norm_num

private theorem natAbs_garnirEigenvalue_sub_one (n m i : ℕ) :
    (garnirEigenvalue n m i - 1).natAbs = Nat.choose (n - i) (m - i) := by
  rw [garnirEigenvalue_def, show (1 : ℤ) - (Nat.choose (n - i) (m - i) : ℤ) * (-1 : ℤ) ^ (m - i) -
      1 = -((Nat.choose (n - i) (m - i) : ℤ) * (-1 : ℤ) ^ (m - i)) by ring,
    Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, mul_one]

private theorem choose_sub_strictAnti_of_lt {n m : ℕ} (hmn : m < n) {i j : ℕ}
    (hij : i < j) (hjm : j ≤ m) :
    Nat.choose (n - j) (m - j) < Nat.choose (n - i) (m - i) := by
  have hstep : ∀ k : ℕ, k + 1 ≤ m →
      Nat.choose (n - (k + 1)) (m - (k + 1)) < Nat.choose (n - k) (m - k) := by
    intro k hk
    have h1 : n - k = (n - (k + 1)) + 1 := by omega
    have h2 : m - k = (m - (k + 1)) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    have hpos : 0 < Nat.choose (n - (k + 1)) (m - (k + 1) + 1) :=
      Nat.choose_pos (by omega)
    exact Nat.lt_add_of_pos_right hpos
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact hstep i hjm
  | succ d ih =>
    exact lt_trans (hstep (i + d + 1) (by omega)) (ih (by omega) (by omega))

/-- For $m < n$, the eigenvalues $w_0, w_1, \dots, w_m$ are pairwise distinct integers. -/
theorem garnirEigenvalue_injective_of_lt {n m : ℕ} (hmn : m < n) :
    Function.Injective fun i : Fin (m + 1) ↦ garnirEigenvalue n m i.1 := by
  intro i j hij
  by_contra hne
  have hval : (garnirEigenvalue n m i.1 - 1).natAbs = (garnirEigenvalue n m j.1 - 1).natAbs :=
    congrArg (fun z : ℤ ↦ (z - 1).natAbs) hij
  rw [natAbs_garnirEigenvalue_sub_one, natAbs_garnirEigenvalue_sub_one] at hval
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact (choose_sub_strictAnti_of_lt hmn hlt (Nat.lt_succ_iff.mp j.2)).ne' hval
  · exact (choose_sub_strictAnti_of_lt hmn hgt (Nat.lt_succ_iff.mp i.2)).ne hval

/-- For $m < n$ and any characteristic-zero field `k`, the cast eigenvalues
$(w_i : k)$ ($0 \le i \le m$) are pairwise distinct. -/
theorem garnirEigenvalue_cast_injective_of_lt (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hmn : m < n) :
    Function.Injective fun i : Fin (m + 1) ↦ (garnirEigenvalue n m i.1 : k) :=
  Int.cast_injective.comp (garnirEigenvalue_injective_of_lt hmn)

/-- For $m < n$ and $i \le m$, $w_i = 0$ if and only if $i = m$. -/
theorem garnirEigenvalue_eq_zero_iff_of_lt {n m i : ℕ} (hmn : m < n) (hi : i ≤ m) :
    garnirEigenvalue n m i = 0 ↔ i = m := by
  constructor
  · intro h0
    have h := garnirEigenvalue_injective_of_lt hmn (a₁ := ⟨i, Nat.lt_succ_of_le hi⟩)
      (a₂ := ⟨m, Nat.lt_succ_self m⟩) (by simpa using h0)
    exact congrArg Fin.val h
  · intro h
    rw [h]
    exact garnirEigenvalue_at_max n m

/-! ## Permutation action on $v_T$ and standard tableau $t$ -/

/-- The initial $n$-subset $T := \{0, \dots, n - 1\} \subseteq \mathrm{Fin}\,(n + m)$. -/
def T0Finset (n m : ℕ) : Finset (Fin (n + m)) :=
  Finset.univ.filter fun x : Fin (n + m) ↦ (x : ℕ) < n

/-- Membership in `T0Finset n m`. -/
theorem mem_T0Finset {n m : ℕ} {x : Fin (n + m)} :
    x ∈ T0Finset n m ↔ (x : ℕ) < n := by
  simp [T0Finset]

/-- Cardinality of `T0Finset n m`. -/
theorem card_T0Finset (n m : ℕ) : (T0Finset n m).card = n := by
  have heq : T0Finset n m = Finset.univ.image (Fin.castAdd m) := by
    ext x
    simp only [mem_T0Finset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
    · rintro ⟨r, rfl⟩; exact r.2
  rw [heq, Finset.card_image_of_injective _ (Fin.castAdd_injective n m), Finset.card_univ,
    Fintype.card_fin]

/-- The bundled initial $n$-subset $T \in \binom{\mathrm{Fin}\,(n + m)}{n}$. -/
def T0Sub (n m : ℕ) : {S : Finset (Fin (n + m)) // S.card = n} :=
  ⟨T0Finset n m, card_T0Finset n m⟩

/-- The underlying `Finset` of `T0Sub n m` is `T0Finset n m`. -/
@[simp]
theorem coe_T0Sub (n m : ℕ) : (T0Sub n m : Finset (Fin (n + m))) = T0Finset n m := by rfl

/-- The $r$-th element of `T0Finset n m` in increasing order is `Fin.castAdd m r`. -/
theorem orderEmbOfFin_T0Finset (n m : ℕ) (r : Fin n) :
    (T0Finset n m).orderEmbOfFin (card_T0Finset n m) r = Fin.castAdd m r := by
  have h := congrFun (Finset.orderEmbOfFin_unique (s := T0Finset n m) (card_T0Finset n m)
    (f := Fin.castAdd m) (fun a ↦ mem_T0Finset.mpr a.2)
    (fun a b hab ↦ hab)) r
  exact h.symm

private theorem orderEmbOfFin_compl_T0Finset (n m : ℕ) (j : Fin m) :
    (Finset.univ \ T0Finset n m).orderEmbOfFin (card_compl_finset rfl (card_T0Finset n m)) j =
      Fin.natAdd n j := by
  have h := congrFun (Finset.orderEmbOfFin_unique (s := Finset.univ \ T0Finset n m)
    (card_compl_finset rfl (card_T0Finset n m)) (f := Fin.natAdd n)
    (fun a ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [mem_T0Finset]; simp⟩)
    (fun a b hab ↦ Nat.add_lt_add_left hab n)) j
  exact h.symm

/-- The $S_{n+m}$-representation on $V_{n,m}$ obtained by transporting `twoColumnTabloidRep`
along `twoColumnCardEquiv hm`. -/
noncomputable def rhoV (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n) :
    Representation k (Equiv.Perm (Fin (n + m))) (twoColumnTabloidSpace k n m) :=
  (twoColumnTabloidRep k n m).comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom

/-- Definitional action of `rhoV k hm` on a permutation. -/
theorem rhoV_apply (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (σ : Equiv.Perm (Fin (n + m))) :
    rhoV k hm σ = twoColumnTabloidRep k n m ((twoColumnCardEquiv hm).symm.permCongr σ) := by rfl

/-- Any permutation preserving $\{0, \dots, n - 1\}$ acts on `vBasisVec k hm (T0Sub n m)` by its
sign. -/
theorem rhoV_apply_vBasisVec_T0_of_preserve (k : Type*) [CommRing k] {n m : ℕ}
    (hm : m ≤ n) (τ : Equiv.Perm (Fin (n + m)))
    (hτ : ∀ x : Fin (n + m), (x : ℕ) < n ↔ (τ x : ℕ) < n) :
    rhoV k hm τ (vBasisVec k hm (T0Sub n m)) =
      ((Equiv.Perm.sign τ : ℤ) : k) • vBasisVec k hm (T0Sub n m) := by
  set β := (twoColumnCardEquiv hm).symm.permCongr τ
  have hβ : β ∈ YoungTableau.colSubgroup (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2) := by
    rw [YoungTableau.mem_colSubgroup]
    intro w
    have h0 : ∀ z : Fin (twoColumnDiagram n m).card,
        YoungTableau.colIndex (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2) z = 0 ↔
          (twoColumnCardEquiv hm z : ℕ) < n := fun z ↦ by
      have hz := mem_colZeroSubset_iff hm (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2)
        (twoColumnCardEquiv hm z)
      rw [colZeroSubset_twoColumnTableau, Equiv.symm_apply_apply] at hz
      exact hz.symm.trans mem_T0Finset
    have h01 : ∀ z, YoungTableau.colIndex (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2) z = 0 ∨
        YoungTableau.colIndex (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2) z = 1 := fun z ↦ by
      rcases (mem_twoColumnDiagram_iff hm).mp
          (YoungTableau.rowIndex_colIndex_mem (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2) z)
        with hc | hc
      · exact Or.inl hc.2
      · exact Or.inr hc.2
    have hbw : twoColumnCardEquiv hm (β w) = τ (twoColumnCardEquiv hm w) := by
      simp [β, Equiv.permCongr_apply]
    rcases h01 w with hw | hw <;> rcases h01 (β w) with hbw' | hbw'
    · rw [hw, hbw']
    · exfalso
      have h1 : (twoColumnCardEquiv hm w : ℕ) < n := (h0 w).mp hw
      have h2 : ¬ (twoColumnCardEquiv hm (β w) : ℕ) < n := by rw [← h0]; omega
      rw [hbw] at h2; exact h2 ((hτ _).mp h1)
    · exfalso
      have h1 : ¬ (twoColumnCardEquiv hm w : ℕ) < n := by rw [← h0]; omega
      have h2 : (twoColumnCardEquiv hm (β w) : ℕ) < n := (h0 (β w)).mp hbw'
      rw [hbw] at h2; exact h1 ((hτ _).mpr h2)
    · rw [hw, hbw']
  rw [vBasisVec_def]
  change SymmetricGroup.columnTabloidRep k (twoColumnDiagram n m) β
      (SymmetricGroup.columnTabloid k (twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2)) = _
  rw [SymmetricGroup.columnTabloidRep_apply_columnTabloid,
    SymmetricGroup.columnTabloid_relabel_of_mem_colSubgroup k hβ, Equiv.Perm.sign_permCongr]

/-- Basis-coordinate formula for $\pi \cdot v_T$ in terms of the inversion counts of $\pi$ on the
two columns $\{0, \dots, n - 1\}$ and $\{n, \dots, n + m - 1\}$. -/
theorem basisCoeff_rhoV_apply_vBasisVec_T0 (k : Type*) [CommRing k] {n m : ℕ}
    (hm : m ≤ n) (π : Equiv.Perm (Fin (n + m)))
    (S : {S : Finset (Fin (n + m)) // S.card = n}) :
    basisCoeff k hm (rhoV k hm π (vBasisVec k hm (T0Sub n m))) S =
      if (T0Finset n m).image π = S.1 then
        (-1 : k) ^ (invCount (fun r : Fin n ↦ (π (Fin.castAdd m r) : ℕ)) +
          invCount (fun j : Fin m ↦ (π (Fin.natAdd n j) : ℕ)))
      else 0 := by
  set β := (twoColumnCardEquiv hm).symm.permCongr π
  set t0 := twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2
  set u := YoungTableau.relabel β t0
  have hcol : colZeroSubset hm u = (T0Finset n m).image π := by
    ext y
    rw [mem_colZeroSubset_iff, Finset.mem_image]
    constructor
    · intro hc
      have hcu : YoungTableau.colIndex t0 (β⁻¹ ((twoColumnCardEquiv hm).symm y)) = 0 := by
        simpa [u, YoungTableau.colIndex_relabel] using hc
      have hx0 : π⁻¹ y ∈ T0Finset n m := by
        change π⁻¹ y ∈ (T0Sub n m).1
        rw [← colZeroSubset_twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2, mem_colZeroSubset_iff]
        convert hcu using 2
        exact (Equiv.eq_symm_apply _).mpr (by simp [β, Equiv.permCongr_apply])
      exact ⟨π⁻¹ y, hx0, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ (T0Sub n m).1 := hx
      rw [← colZeroSubset_twoColumnTableau hm (T0Sub n m).1 (T0Sub n m).2,
        mem_colZeroSubset_iff] at hx'
      have hcu : YoungTableau.colIndex t0 (β⁻¹ ((twoColumnCardEquiv hm).symm (π x))) = 0 := by
        convert hx' using 2
        exact (Equiv.symm_apply_eq _).mpr (by simp [β, Equiv.permCongr_apply])
      simpa [u, YoungTableau.colIndex_relabel] using hcu
  have hu0 : ∀ r : Fin n,
      u (twoColumnFinSumEquiv hm (Fin.castAdd m r)) =
        (twoColumnCardEquiv hm).symm (π (Fin.castAdd m r)) := by
    intro r
    rw [twoColumnFinSumEquiv_castAdd, show u = YoungTableau.relabel β t0 from rfl,
      YoungTableau.relabel_apply,
      twoColumnTableau_apply_col_zero hm (T0Sub n m).1 (T0Sub n m).2 r.2]
    have hord : ((T0Sub n m).1.orderEmbOfFin (T0Sub n m).2) r = Fin.castAdd m r :=
      orderEmbOfFin_T0Finset n m r
    rw [show (⟨(r : ℕ), r.2⟩ : Fin n) = r from rfl, hord]
    simp [β, Equiv.permCongr_apply]
  have hu1 : ∀ j : Fin m,
      u (twoColumnFinSumEquiv hm (Fin.natAdd n j)) =
        (twoColumnCardEquiv hm).symm (π (Fin.natAdd n j)) := by
    intro j
    rw [twoColumnFinSumEquiv_natAdd, show u = YoungTableau.relabel β t0 from rfl,
      YoungTableau.relabel_apply,
      twoColumnTableau_apply_col_one hm (T0Sub n m).1 (T0Sub n m).2 j.2]
    have hord : ((Finset.univ \ (T0Sub n m).1).orderEmbOfFin
        (card_compl_finset rfl (T0Sub n m).2)) j = Fin.natAdd n j :=
      orderEmbOfFin_compl_T0Finset n m j
    rw [show (⟨(j : ℕ), j.2⟩ : Fin m) = j from rfl, hord]
    simp [β, Equiv.permCongr_apply]
  let f₀ : Fin n → ℕ := fun r ↦ (π (Fin.castAdd m r) : ℕ)
  let f₁ : Fin m → ℕ := fun j ↦ (π (Fin.natAdd n j) : ℕ)
  have hf₀_inj : Function.Injective f₀ := fun a b h ↦
    Fin.castAdd_injective n m (π.injective (Fin.ext h))
  have hf₁_inj : Function.Injective f₁ := fun a b h ↦
    Fin.natAdd_injective m n (π.injective (Fin.ext h))
  let σ₀ := colZeroPermOfList f₀ hf₀_inj
  let σ₁ := colZeroPermOfList f₁ hf₁_inj
  let cPerm : Equiv.Perm ↥(twoColumnDiagram n m).cells :=
    (twoColumnFinSumEquiv hm).permCongr (Equiv.Perm.finSumPerm σ₀⁻¹ σ₁⁻¹)
  let γ : Equiv.Perm (Fin (twoColumnDiagram n m).card) := u.permCongr cPerm
  have hγ_mem : γ ∈ u.colSubgroup := by
    rw [YoungTableau.mem_colSubgroup]
    intro w
    rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def]
    change (u.symm (u (cPerm (u.symm w))) : ℕ × ℕ).2 = (u.symm w : ℕ × ℕ).2
    rw [Equiv.symm_apply_apply]
    obtain ⟨z, hz⟩ := (twoColumnFinSumEquiv hm).surjective (u.symm w)
    rw [← hz]
    cases z using Fin.addCases with
    | left r =>
      simp only [cPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.finSumPerm_apply_castAdd]
      rw [twoColumnFinSumEquiv_castAdd, twoColumnFinSumEquiv_castAdd,
        coe_mkTwoColumnCell, coe_mkTwoColumnCell]
    | right j =>
      simp only [cPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.finSumPerm_apply_natAdd]
      rw [twoColumnFinSumEquiv_natAdd, twoColumnFinSumEquiv_natAdd,
        coe_mkTwoColumnCell, coe_mkTwoColumnCell]
  have hrel_strict : (YoungTableau.relabel γ u).IsColumnStrict := by
    rw [YoungTableau.isColumnStrict_iff]
    rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hcol_eq hrow
    dsimp only at hcol_eq hrow
    subst hcol_eq
    have hcard0 : (Finset.univ.image f₀).card = n := by
      rw [Finset.card_image_of_injective _ hf₀_inj, Finset.card_univ, Fintype.card_fin]
    have hcard1 : (Finset.univ.image f₁).card = m := by
      rw [Finset.card_image_of_injective _ hf₁_inj, Finset.card_univ, Fintype.card_fin]
    rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp h₂) with
      ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩
    · have hr1 : r₁ < n := lt_trans hrow hr2
      have hval : ∀ a : Fin n,
          (twoColumnCardEquiv hm ((YoungTableau.relabel γ u)
            (twoColumnFinSumEquiv hm (Fin.castAdd m a))) : ℕ) =
            ((Finset.univ.image f₀).orderEmbOfFin hcard0 a : ℕ) := by
        intro a
        rw [YoungTableau.relabel_apply]
        have hγu : γ (u (twoColumnFinSumEquiv hm (Fin.castAdd m a))) =
            u (twoColumnFinSumEquiv hm (Fin.castAdd m (σ₀⁻¹ a))) := by
          change u (cPerm (u.symm (u (twoColumnFinSumEquiv hm (Fin.castAdd m a))))) = _
          rw [Equiv.symm_apply_apply]
          simp only [cPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.Perm.finSumPerm_apply_castAdd]
        rw [hγu, hu0, Equiv.apply_symm_apply]
        change f₀ (σ₀⁻¹ a) = _
        have h_ord : ((Finset.univ.image f₀).orderIsoOfFin hcard0).symm
            ⟨f₀ (σ₀⁻¹ a), Finset.mem_image_of_mem f₀ (Finset.mem_univ _)⟩ = a := by
          rw [← colZeroPermOfList_apply f₀ hf₀_inj (σ₀⁻¹ a) hcard0]
          exact σ₀.apply_symm_apply a
        conv_rhs => rw [← h_ord, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have h1' : (⟨(r₁, 0), h₁⟩ : ↥(twoColumnDiagram n m).cells) =
          twoColumnFinSumEquiv hm (Fin.castAdd m ⟨r₁, hr1⟩) :=
        Subtype.ext (by rw [twoColumnFinSumEquiv_castAdd, coe_mkTwoColumnCell])
      have h2' : (⟨(r₂, 0), h₂⟩ : ↥(twoColumnDiagram n m).cells) =
          twoColumnFinSumEquiv hm (Fin.castAdd m ⟨r₂, hr2⟩) :=
        Subtype.ext (by rw [twoColumnFinSumEquiv_castAdd, coe_mkTwoColumnCell])
      rw [h1', h2', ← twoColumnCardEquiv_lt_iff hm, Fin.lt_def, hval, hval]
      exact ((Finset.univ.image f₀).orderEmbOfFin hcard0).lt_iff_lt.mpr hrow
    · have hr1 : r₁ < m := lt_trans hrow hr2
      have hval : ∀ j : Fin m,
          (twoColumnCardEquiv hm ((YoungTableau.relabel γ u)
            (twoColumnFinSumEquiv hm (Fin.natAdd n j))) : ℕ) =
            ((Finset.univ.image f₁).orderEmbOfFin hcard1 j : ℕ) := by
        intro j
        rw [YoungTableau.relabel_apply]
        have hγu : γ (u (twoColumnFinSumEquiv hm (Fin.natAdd n j))) =
            u (twoColumnFinSumEquiv hm (Fin.natAdd n (σ₁⁻¹ j))) := by
          change u (cPerm (u.symm (u (twoColumnFinSumEquiv hm (Fin.natAdd n j))))) = _
          rw [Equiv.symm_apply_apply]
          simp only [cPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.Perm.finSumPerm_apply_natAdd]
        rw [hγu, hu1, Equiv.apply_symm_apply]
        change f₁ (σ₁⁻¹ j) = _
        have h_ord : ((Finset.univ.image f₁).orderIsoOfFin hcard1).symm
            ⟨f₁ (σ₁⁻¹ j), Finset.mem_image_of_mem f₁ (Finset.mem_univ _)⟩ = j := by
          rw [← colZeroPermOfList_apply f₁ hf₁_inj (σ₁⁻¹ j) hcard1]
          exact σ₁.apply_symm_apply j
        conv_rhs => rw [← h_ord, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have h1' : (⟨(r₁, 1), h₁⟩ : ↥(twoColumnDiagram n m).cells) =
          twoColumnFinSumEquiv hm (Fin.natAdd n ⟨r₁, hr1⟩) :=
        Subtype.ext (by rw [twoColumnFinSumEquiv_natAdd, coe_mkTwoColumnCell])
      have h2' : (⟨(r₂, 1), h₂⟩ : ↥(twoColumnDiagram n m).cells) =
          twoColumnFinSumEquiv hm (Fin.natAdd n ⟨r₂, hr2⟩) :=
        Subtype.ext (by rw [twoColumnFinSumEquiv_natAdd, coe_mkTwoColumnCell])
      rw [h1', h2', ← twoColumnCardEquiv_lt_iff hm, Fin.lt_def, hval, hval]
      exact ((Finset.univ.image f₁).orderEmbOfFin hcard1).lt_iff_lt.mpr hrow
  have hcolSort_eq : u.colSortPerm = γ := by
    have hconj : u.colSortPerm * γ⁻¹ ∈ (YoungTableau.relabel γ u).colSubgroup := by
      rw [YoungTableau.mem_colSubgroup]
      intro w
      rw [YoungTableau.colIndex_relabel (σ := γ) (t := u),
        YoungTableau.colIndex_relabel (σ := γ) (t := u)]
      have hstep1 : u.colIndex (γ⁻¹ ((u.colSortPerm * γ⁻¹) w)) =
          u.colIndex ((u.colSortPerm * γ⁻¹) w) :=
        YoungTableau.mem_colSubgroup.mp (inv_mem hγ_mem) _
      have hstep2 : u.colIndex ((u.colSortPerm * γ⁻¹) w) = u.colIndex (γ⁻¹ w) :=
        YoungTableau.mem_colSubgroup.mp (YoungTableau.colSortPerm_mem_colSubgroup u) (γ⁻¹ w)
      exact hstep1.trans hstep2
    have hre := YoungTableau.eq_of_isColumnStrict_of_mem_colSubgroup
      hrel_strict (YoungTableau.sortCol_isColumnStrict u) hconj
      (by rw [YoungTableau.relabel_relabel, mul_assoc, inv_mul_cancel, mul_one,
        YoungTableau.relabel_colSortPerm])
    exact eq_of_mul_inv_eq_one hre.1
  have hsign : ((Equiv.Perm.sign u.colSortPerm : ℤ) : k) =
      (-1 : k) ^ (invCount f₀ + invCount f₁) := by
    rw [hcolSort_eq]
    change ((Equiv.Perm.sign (u.permCongr cPerm) : ℤ) : k) = _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_finSumPerm,
      Equiv.Perm.sign_inv, Equiv.Perm.sign_inv, sign_colZeroPermOfList, sign_colZeroPermOfList,
      ← pow_add]
    simp
  rw [basisCoeff_def, vBasisVec_def]
  change (vBasis k hm).repr
    (SymmetricGroup.columnTabloidRep k (twoColumnDiagram n m) β (SymmetricGroup.columnTabloid k t0))
    S = _
  rw [SymmetricGroup.columnTabloidRep_apply_columnTabloid, vBasis_repr_columnTabloid, hcol, hsign]

/-! ### Standard Young tableau $t$ of shape $2^i 1^{n+m-2i}$ -/

private theorem mem_twoColumnIdxDiagram_iff {n m i r c : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    (r, c) ∈ twoColumnIdxDiagram n m i ↔ (r < n + m - i ∧ c = 0) ∨ (r < i ∧ c = 1) := by
  rw [twoColumnIdxDiagram_def, mem_twoColumnDiagram_iff (by omega)]

private def eigTableauFun {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (c : ↥(twoColumnIdxDiagram n m i).cells) : Fin (twoColumnIdxDiagram n m i).card :=
  (finCongr (card_twoColumnIdxDiagram hm hi)).symm <|
    if hc : (c : ℕ × ℕ).2 = 0 then
      have hr : (c : ℕ × ℕ).1 < n + m - i := by
        rcases (mem_twoColumnIdxDiagram_iff hm hi).mp ((YoungDiagram.mem_cells _).mp c.2)
          with h | h
        · exact h.1
        · exact absurd (hc.symm.trans h.2) (by decide)
      if hlt : (c : ℕ × ℕ).1 < n then ⟨(c : ℕ × ℕ).1, by omega⟩
      else ⟨(c : ℕ × ℕ).1 + i, by omega⟩
    else
      have hr : (c : ℕ × ℕ).1 < i := by
        rcases (mem_twoColumnIdxDiagram_iff hm hi).mp ((YoungDiagram.mem_cells _).mp c.2)
          with h | h
        · exact absurd h.2 hc
        · exact h.1
      ⟨n + (c : ℕ × ℕ).1, by omega⟩

private def eigTableauInv {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (z : Fin (twoColumnIdxDiagram n m i).card) : ↥(twoColumnIdxDiagram n m i).cells :=
  let x := (finCongr (card_twoColumnIdxDiagram hm hi) z : ℕ)
  have hx : x < n + m := (finCongr (card_twoColumnIdxDiagram hm hi) z).2
  if h1 : x < n then
    ⟨(x, 0), (YoungDiagram.mem_cells _).mpr
      ((mem_twoColumnIdxDiagram_iff hm hi).mpr (Or.inl ⟨by omega, rfl⟩))⟩
  else if h2 : x < n + i then
    ⟨(x - n, 1), (YoungDiagram.mem_cells _).mpr
      ((mem_twoColumnIdxDiagram_iff hm hi).mpr (Or.inr ⟨by omega, rfl⟩))⟩
  else
    ⟨(x - i, 0), (YoungDiagram.mem_cells _).mpr
      ((mem_twoColumnIdxDiagram_iff hm hi).mpr (Or.inl ⟨by omega, rfl⟩))⟩

/-- The standard Young tableau $t$ of shape $2^i 1^{n+m-2i}$ whose first column is
$0, \dots, n - 1, n + i, \dots, n + m - 1$ and whose second column is $n, \dots, n + i - 1$. -/
def eigTableau {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    TauCeti.YoungTableau (twoColumnIdxDiagram n m i) where
  toFun := eigTableauFun hm hi
  invFun := eigTableauInv hm hi
  left_inv c := by
    dsimp only [eigTableauFun, eigTableauInv]
    rcases (mem_twoColumnIdxDiagram_iff hm hi).mp ((YoungDiagram.mem_cells _).mp c.2)
      with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · simp only [hc, ↓reduceDIte]
      by_cases hlt : (c : ℕ × ℕ).1 < n
      · simp only [hlt, ↓reduceDIte, Equiv.apply_symm_apply]
        exact Subtype.ext (Prod.ext rfl hc.symm)
      · have hge1 : ¬ ((c : ℕ × ℕ).1 + i < n) := by omega
        have hge2 : ¬ ((c : ℕ × ℕ).1 + i < n + i) := by omega
        simp only [hlt, ↓reduceDIte, Equiv.apply_symm_apply, hge1, hge2]
        exact Subtype.ext (Prod.ext (Nat.add_sub_cancel _ i) hc.symm)
    · have hne : (c : ℕ × ℕ).2 ≠ 0 := by rw [hc]; decide
      have h1 : ¬ (n + (c : ℕ × ℕ).1 < n) := Nat.not_lt.mpr (Nat.le_add_right n _)
      have h2 : n + (c : ℕ × ℕ).1 < n + i := Nat.add_lt_add_left hr n
      simp only [hne, ↓reduceDIte, Equiv.apply_symm_apply, h1, h2]
      exact Subtype.ext (Prod.ext (Nat.add_sub_cancel_left n _) hc.symm)
  right_inv z := by
    dsimp only [eigTableauFun, eigTableauInv]
    apply (finCongr (card_twoColumnIdxDiagram hm hi)).injective
    have hx : (finCongr (card_twoColumnIdxDiagram hm hi) z : ℕ) < n + m :=
      (finCongr (card_twoColumnIdxDiagram hm hi) z).2
    by_cases h1 : (finCongr (card_twoColumnIdxDiagram hm hi) z : ℕ) < n
    · simp only [h1, ↓reduceDIte, Equiv.apply_symm_apply]
    · by_cases h2 : (finCongr (card_twoColumnIdxDiagram hm hi) z : ℕ) < n + i
      · simp only [h1, h2, ↓reduceDIte, one_ne_zero, Equiv.apply_symm_apply]
        exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h1))
      · have h3 : ¬ ((finCongr (card_twoColumnIdxDiagram hm hi) z : ℕ) - i < n) := by omega
        simp only [h1, h2, h3, ↓reduceDIte, Equiv.apply_symm_apply]
        exact Fin.ext (Nat.sub_add_cancel (by omega))

private theorem eigTableau_rowIndex {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) (x : Fin (n + m)) :
    YoungTableau.rowIndex (eigTableau hm hi)
        ((finCongr (card_twoColumnIdxDiagram hm hi)).symm x) =
      if (x : ℕ) < n then (x : ℕ)
      else if (x : ℕ) < n + i then (x : ℕ) - n
      else (x : ℕ) - i := by
  rw [YoungTableau.rowIndex_def]
  change (eigTableauInv hm hi ((finCongr (card_twoColumnIdxDiagram hm hi)).symm x) : ℕ × ℕ).1 = _
  dsimp only [eigTableauInv]
  simp only [Equiv.apply_symm_apply]
  split_ifs <;> rfl

private theorem eigTableau_colIndex {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) (x : Fin (n + m)) :
    YoungTableau.colIndex (eigTableau hm hi)
        ((finCongr (card_twoColumnIdxDiagram hm hi)).symm x) =
      if n ≤ (x : ℕ) ∧ (x : ℕ) < n + i then 1 else 0 := by
  rw [YoungTableau.colIndex_def]
  change (eigTableauInv hm hi ((finCongr (card_twoColumnIdxDiagram hm hi)).symm x) : ℕ × ℕ).2 = _
  dsimp only [eigTableauInv]
  simp only [Equiv.apply_symm_apply]
  by_cases h1 : (x : ℕ) < n
  · have hnot : ¬ (n ≤ (x : ℕ) ∧ (x : ℕ) < n + i) := by omega
    simp [h1, hnot]
  · by_cases h2 : (x : ℕ) < n + i
    · have hok : n ≤ (x : ℕ) ∧ (x : ℕ) < n + i := by omega
      simp [h1, h2, hok]
    · simp [h1, h2]

/-- Membership criterion for the row stabilizer of `eigTableau hm hi` transferred to
`Equiv.Perm (Fin (n + m))`. -/
theorem mem_rowSubgroup_eigTableau_iff {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (α : Equiv.Perm (Fin (n + m))) :
    (finCongr (card_twoColumnIdxDiagram hm hi)).symm.permCongr α ∈
        YoungTableau.rowSubgroup (eigTableau hm hi) ↔
      (∀ x : Fin (n + m),
        ((x : ℕ) < i → (α x : ℕ) = (x : ℕ) ∨ (α x : ℕ) = n + (x : ℕ)) ∧
        (i ≤ (x : ℕ) ∧ (x : ℕ) < n → α x = x) ∧
        (n ≤ (x : ℕ) ∧ (x : ℕ) < n + i → (α x : ℕ) = (x : ℕ) ∨ (α x : ℕ) = (x : ℕ) - n) ∧
        (n + i ≤ (x : ℕ) → α x = x)) := by
  rw [YoungTableau.mem_rowSubgroup]
  have heq : (∀ z, YoungTableau.rowIndex (eigTableau hm hi)
      ((finCongr (card_twoColumnIdxDiagram hm hi)).symm.permCongr α z) =
      YoungTableau.rowIndex (eigTableau hm hi) z) ↔
      ∀ x : Fin (n + m),
        (if (α x : ℕ) < n then (α x : ℕ) else if (α x : ℕ) < n + i then (α x : ℕ) - n
          else (α x : ℕ) - i) =
        (if (x : ℕ) < n then (x : ℕ) else if (x : ℕ) < n + i then (x : ℕ) - n
          else (x : ℕ) - i) := by
    constructor
    · intro h x
      have hx := h ((finCongr (card_twoColumnIdxDiagram hm hi)).symm x)
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hx
      rwa [eigTableau_rowIndex, eigTableau_rowIndex] at hx
    · intro h z
      set x := finCongr (card_twoColumnIdxDiagram hm hi) z
      have hz : z = (finCongr (card_twoColumnIdxDiagram hm hi)).symm x :=
        (Equiv.symm_apply_apply _ z).symm
      rw [hz]
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        eigTableau_rowIndex]
      exact h x
  rw [heq]
  constructor
  · intro h x
    have hx := h x
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ Fin.ext ?_, fun h3 ↦ ?_, fun h4 ↦ Fin.ext ?_⟩
    · split_ifs at hx <;> omega
    · split_ifs at hx <;> omega
    · split_ifs at hx <;> omega
    · split_ifs at hx <;> omega
  · intro h x
    have ⟨h1, h2, h3, h4⟩ := h x
    by_cases ha : (x : ℕ) < i
    · rcases h1 ha with he | he <;> split_ifs <;> omega
    · by_cases hb : (x : ℕ) < n
      · rw [h2 ⟨by omega, hb⟩]
      · by_cases hc : (x : ℕ) < n + i
        · rcases h3 ⟨by omega, hc⟩ with he | he <;> split_ifs <;> omega
        · rw [h4 (by omega)]

/-- Membership criterion for the column stabilizer of `eigTableau hm hi` transferred to
`Equiv.Perm (Fin (n + m))`. -/
theorem mem_colSubgroup_eigTableau_iff {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m)
    (β : Equiv.Perm (Fin (n + m))) :
    (finCongr (card_twoColumnIdxDiagram hm hi)).symm.permCongr β ∈
        YoungTableau.colSubgroup (eigTableau hm hi) ↔
      ∀ x : Fin (n + m),
        (n ≤ (β x : ℕ) ∧ (β x : ℕ) < n + i) ↔ (n ≤ (x : ℕ) ∧ (x : ℕ) < n + i) := by
  rw [YoungTableau.mem_colSubgroup]
  constructor
  · intro h x
    have hx := h ((finCongr (card_twoColumnIdxDiagram hm hi)).symm x)
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      eigTableau_colIndex] at hx
    by_cases h1 : n ≤ (β x : ℕ) ∧ (β x : ℕ) < n + i <;>
      by_cases h2 : n ≤ (x : ℕ) ∧ (x : ℕ) < n + i
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte] at hx; exact absurd hx (by decide)
    · simp only [h1, h2, ↓reduceIte] at hx; exact absurd hx (by decide)
    · exact iff_of_false h1 h2
  · intro h z
    set x := finCongr (card_twoColumnIdxDiagram hm hi) z
    have hz : z = (finCongr (card_twoColumnIdxDiagram hm hi)).symm x :=
      (Equiv.symm_apply_apply _ z).symm
    rw [hz]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      eigTableau_colIndex]
    have hx := h x
    split_ifs with h1 h2 <;> tauto

end Papers.arxiv_2307_00587
