module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Balanced Tensor Flattenings and $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$

Index concatenation, the Young subgroup $\mathfrak{S}_{k,k}$, the block swap $\tau$, the
semidirect product $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$, and balanced tensor
flattenings from Dartois–Male–Nechita (`arXiv:2307.11439v1`).

## Main declarations

- `joinIdx`: concatenation of two `k`-tuples into a `2k`-tuple.
- `permGluing`, `permGluingHom`: gluing permutation $\eta_1 \sqcup \eta_2 \in \mathfrak{S}_{2k}$.
- `youngSubgroup`, `card_youngSubgroup`, `index_youngSubgroup`: Young subgroup
  $\mathfrak{S}_{k,k} \le \mathfrak{S}_{2k}$ of order $(k!)^2$.
- `swapPerm`, `youngSwapSubgroup`, `card_youngSwapSubgroup`, `index_youngSwapSubgroup`:
  block-swap $\tau$ and semidirect product $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$
  of order $2(k!)^2$.
- `flattening`, `flattening_swapPerm_mul`: balanced matrix flattening $M_\sigma$ and transposition
  law $M_{\tau \sigma} = M_\sigma^\top$.

## Source correspondence

Formalizes Definition `\label{def:flattening_from_symm_action}` (`\eqref{PermutatedMatrix}`) and
the Young subgroup / semidirect product facts in Section 2.2 of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2307_11439

/-! ### Index Concatenation, $\mathfrak{S}_{k,k}$, Swap $\tau$, and Flattenings -/

section PermutationsAndFlattenings

/-- Concatenate `u, v : Fin k → V` into `Fin (2 * k) → V`. -/
def joinIdx {V : Type*} {k : ℕ} (u v : Fin k → V) : Fin (2 * k) → V :=
  fun r ↦ if hr : (r : ℕ) < k then u ⟨r, hr⟩ else v ⟨r - k, by omega⟩

@[simp] theorem joinIdx_lt {V : Type*} {k : ℕ} (u v : Fin k → V) {r : ℕ} (hr : r < k) :
    joinIdx u v ⟨r, by omega⟩ = u ⟨r, hr⟩ := by simp [joinIdx, hr]

@[simp] theorem joinIdx_ge {V : Type*} {k : ℕ} (u v : Fin k → V) {r : ℕ} (hr : r < k) :
    joinIdx u v ⟨r + k, by omega⟩ = v ⟨r, hr⟩ := by
  have hnot : ¬ (r + k < k) := by omega
  simp [joinIdx, hnot]

/-- Postcomposition commutes with `joinIdx`. -/
theorem comp_joinIdx {V W : Type*} {k : ℕ} (f : V → W) (u v : Fin k → V) :
    f ∘ joinIdx u v = joinIdx (f ∘ u) (f ∘ v) := funext fun r ↦ by
  by_cases hr : (r : ℕ) < k
  · simp [joinIdx, hr]
  · have hge : ¬ ((r : ℕ) < k) := hr
    simp [joinIdx, hge]

/-- `joinIdx u v` is injective iff `u` and `v` are injective with disjoint ranges. -/
theorem joinIdx_injective_iff {V : Type*} {k : ℕ} (u v : Fin k → V) :
    Function.Injective (joinIdx u v) ↔
      Function.Injective u ∧ Function.Injective v ∧ ∀ i j : Fin k, u i ≠ v j := by
  refine ⟨fun hinj ↦ ⟨fun i j hij ↦ Fin.ext ?_, fun i j hij ↦ Fin.ext ?_, fun i j hij ↦ ?_⟩,
      fun ⟨hu, hv, huv⟩ r₁ r₂ hr ↦ ?_⟩
  · simpa using congrArg Fin.val (hinj (show joinIdx u v ⟨i.val, by omega⟩ =
      joinIdx u v ⟨j.val, by omega⟩ by simp [i.isLt, j.isLt, hij]))
  · have h := congrArg Fin.val (hinj (show joinIdx u v ⟨i.val + k, by omega⟩ =
      joinIdx u v ⟨j.val + k, by omega⟩ by simp [hij]))
    simp at h; omega
  · have h := congrArg Fin.val (hinj (show joinIdx u v ⟨i.val, by omega⟩ =
      joinIdx u v ⟨j.val + k, by omega⟩ by simp [i.isLt, hij]))
    simp at h; omega
  · by_cases h₁ : r₁.val < k <;> by_cases h₂ : r₂.val < k
    · have := hu (by simpa [joinIdx, h₁, h₂] using hr)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exact absurd (by simpa [joinIdx, h₁, h₂] using hr : u _ = v _) (huv _ _)
    · exact absurd (by simpa [joinIdx, h₁, h₂] using hr.symm : u _ = v _) (huv _ _)
    · have := congrArg Fin.val (hv (by simpa [joinIdx, h₁, h₂] using hr))
      exact Fin.ext (by simp at this; omega)

/-- Gluing permutation $\eta_1 \sqcup \eta_2 \in \mathfrak{S}_{2k}$ acting as $\eta_1$ on
`0, ..., k - 1` and as $\eta_2$ shifted by $k$ on `k, ..., 2k - 1`. -/
def permGluing {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) where
  toFun r := if hr : (r : ℕ) < k then ⟨(η₁ ⟨r, hr⟩ : ℕ), by omega⟩
    else ⟨(η₂ ⟨r - k, by omega⟩ : ℕ) + k, by omega⟩
  invFun r := if hr : (r : ℕ) < k then ⟨(η₁⁻¹ ⟨r, hr⟩ : ℕ), by omega⟩
    else ⟨(η₂⁻¹ ⟨r - k, by omega⟩ : ℕ) + k, by omega⟩
  left_inv r := by
    by_cases hr : (r : ℕ) < k
    · simp [hr]
    · have hge : ¬ ((η₂ ⟨r.1 - k, by omega⟩ : ℕ) + k < k) := by omega
      have harg : (⟨((η₂ ⟨r.1 - k, by omega⟩ : ℕ) + k) - k, by omega⟩ : Fin k) =
          η₂ ⟨r.1 - k, by omega⟩ := Fin.ext (by simp)
      simp only [hr, ↓reduceDIte, hge]; ext
      change (η₂⁻¹ ⟨((η₂ ⟨r.1 - k, by omega⟩ : ℕ) + k) - k, _⟩ : ℕ) + k = r.1
      rw [harg, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; change r.1 - k + k = r.1; omega
  right_inv r := by
    by_cases hr : (r : ℕ) < k
    · simp [hr]
    · have hge : ¬ ((η₂⁻¹ ⟨r.1 - k, by omega⟩ : ℕ) + k < k) := by omega
      have harg : (⟨((η₂⁻¹ ⟨r.1 - k, by omega⟩ : ℕ) + k) - k, by omega⟩ : Fin k) =
          η₂⁻¹ ⟨r.1 - k, by omega⟩ := Fin.ext (by simp)
      simp only [hr, ↓reduceDIte, hge]; ext
      change (η₂ ⟨((η₂⁻¹ ⟨r.1 - k, by omega⟩ : ℕ) + k) - k, _⟩ : ℕ) + k = r.1
      rw [harg, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; change r.1 - k + k = r.1; omega

@[simp] theorem permGluing_apply_lt {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k)) {r : ℕ} (hr : r < k) :
    permGluing η₁ η₂ ⟨r, by omega⟩ = ⟨(η₁ ⟨r, hr⟩ : ℕ), by omega⟩ := by simp [permGluing, hr]

@[simp] theorem permGluing_apply_ge {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k)) {r : ℕ} (hr : r < k) :
    permGluing η₁ η₂ ⟨r + k, by omega⟩ = ⟨(η₂ ⟨r, hr⟩ : ℕ) + k, by omega⟩ := by
  have hnot : ¬ (r + k < k) := by omega
  simp [permGluing, hnot]

@[simp] theorem permGluing_one {k : ℕ} : permGluing (1 : Equiv.Perm (Fin k)) 1 = 1 := by
  ext r; by_cases hr : (r : ℕ) < k
  · simp [permGluing, hr]
  · simp only [permGluing, Equiv.coe_fn_mk, hr, ↓reduceDIte, Equiv.Perm.one_apply, Fin.val_mk]
    omega

@[simp] theorem permGluing_mul {k : ℕ} (η₁ η₁' η₂ η₂' : Equiv.Perm (Fin k)) :
    permGluing η₁ η₂ * permGluing η₁' η₂' = permGluing (η₁ * η₁') (η₂ * η₂') := by
  ext r; by_cases hr : (r : ℕ) < k
  · simp [Equiv.Perm.mul_apply, permGluing, hr]
  · have hge : ¬ ((η₂' ⟨r.1 - k, by omega⟩ : ℕ) + k < k) := by omega
    simp only [Equiv.Perm.mul_apply, permGluing, Equiv.coe_fn_mk, hr, ↓reduceDIte, hge, Fin.val_mk]
    congr 2; ext; simp

@[simp] theorem permGluing_inv {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k)) :
    (permGluing η₁ η₂)⁻¹ = permGluing η₁⁻¹ η₂⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, permGluing_mul, mul_inv_cancel, mul_inv_cancel, permGluing_one]

/-- Group embedding sending `(η₁, η₂)` to `permGluing η₁ η₂`. -/
def permGluingHom (k : ℕ) :
    Equiv.Perm (Fin k) × Equiv.Perm (Fin k) →* Equiv.Perm (Fin (2 * k)) where
  toFun p := permGluing p.1 p.2
  map_one' := permGluing_one
  map_mul' p q := (permGluing_mul p.1 q.1 p.2 q.2).symm

@[simp] theorem permGluingHom_apply {k : ℕ} (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
    permGluingHom k p = permGluing p.1 p.2 := by rw [permGluingHom]; rfl

/-- Injectivity of the gluing homomorphism `permGluingHom`. -/
theorem permGluingHom_injective (k : ℕ) : Function.Injective (permGluingHom k) := by
  intro ⟨η₁, η₂⟩ ⟨η₁', η₂'⟩ h; ext1
  · ext i; simpa [permGluing, i.isLt] using
      congr_arg (fun σ : Equiv.Perm (Fin (2 * k)) ↦ (σ ⟨i.1, by omega⟩ : ℕ)) h
  · ext i
    have hi := congr_arg (fun σ : Equiv.Perm (Fin (2 * k)) ↦ (σ ⟨i.1 + k, by omega⟩ : ℕ)) h
    have hnot : ¬ (i.1 + k < k) := by omega
    simp only [permGluingHom_apply, permGluing, Equiv.coe_fn_mk, hnot, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta] at hi
    exact Nat.add_right_cancel hi

/-- Young subgroup $\mathfrak{S}_{k,k} \le \mathfrak{S}_{2k}$. -/
def youngSubgroup (k : ℕ) : Subgroup (Equiv.Perm (Fin (2 * k))) := (permGluingHom k).range

theorem mem_youngSubgroup_iff {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    σ ∈ youngSubgroup k ↔ ∃ η₁ η₂ : Equiv.Perm (Fin k), permGluing η₁ η₂ = σ := by
  simp [youngSubgroup, MonoidHom.mem_range, Prod.exists]

/-- Order of the Young subgroup: $|\mathfrak{S}_{k,k}| = (k!)^2$. -/
theorem card_youngSubgroup (k : ℕ) : Nat.card (youngSubgroup k) = (k.factorial) ^ 2 := by
  have heq : Nat.card (youngSubgroup k) = Nat.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :=
    (Nat.card_congr (Equiv.ofBijective (fun p ↦ (⟨permGluingHom k p, p, rfl⟩ : youngSubgroup k))
      ⟨fun _ _ h ↦ permGluingHom_injective k (Subtype.ext_iff.mp h),
        fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩)).symm
  rw [heq, Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin, sq]

/-- Index of the Young subgroup in $\mathfrak{S}_{2k}$: $(2k)! / (k!)^2$. -/
theorem index_youngSubgroup (k : ℕ) :
    (youngSubgroup k).index = (2 * k).factorial / (k.factorial) ^ 2 := by
  rw [(youngSubgroup k).index_eq_card_div, card_youngSubgroup, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Involution $\tau \in \mathfrak{S}_{2k}$ swapping the first $k$ and last $k$ coordinates. -/
def swapPerm (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun r := if hr : (r : ℕ) < k then ⟨r + k, by omega⟩ else ⟨r - k, by omega⟩
  invFun r := if hr : (r : ℕ) < k then ⟨r + k, by omega⟩ else ⟨r - k, by omega⟩
  left_inv r := by
    by_cases hr : (r : ℕ) < k
    · have hge : ¬ (r.1 + k < k) := by omega
      simp [hr, hge]
    · have hlt : r.1 - k < k := by omega
      simp [hr, hlt, Fin.ext_iff]; omega
  right_inv r := by
    by_cases hr : (r : ℕ) < k
    · have hge : ¬ (r.1 + k < k) := by omega
      simp [hr, hge]
    · have hlt : r.1 - k < k := by omega
      simp [hr, hlt, Fin.ext_iff]; omega

@[simp] theorem swapPerm_apply_lt {k : ℕ} {r : ℕ} (hr : r < k) :
    swapPerm k ⟨r, by omega⟩ = ⟨r + k, by omega⟩ := by simp [swapPerm, hr]

@[simp] theorem swapPerm_apply_ge {k : ℕ} {r : ℕ} (hr : r < k) :
    swapPerm k ⟨r + k, by omega⟩ = ⟨r, by omega⟩ := by
  have hnot : ¬ (r + k < k) := by omega
  simp [swapPerm, hnot]

@[simp] theorem swapPerm_mul_self (k : ℕ) : swapPerm k * swapPerm k = 1 := by
  ext r; by_cases hr : (r : ℕ) < k
  · have hge : ¬ (r.1 + k < k) := by omega
    simp [swapPerm, hr, hge]
  · have hlt : r.1 - k < k := by omega
    simp [swapPerm, hr, hlt]; omega

@[simp] theorem swapPerm_inv (k : ℕ) : (swapPerm k)⁻¹ = swapPerm k := by
  rw [inv_eq_iff_mul_eq_one, swapPerm_mul_self]

/-- Conjugation relation $\tau (\eta_1 \sqcup \eta_2) = (\eta_2 \sqcup \eta_1) \tau$. -/
theorem swapPerm_conj_permGluing {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k)) :
    swapPerm k * permGluing η₁ η₂ = permGluing η₂ η₁ * swapPerm k := by
  ext r; by_cases hr : (r : ℕ) < k
  · have hge : ¬ (r.1 + k < k) := by omega
    have harg : (⟨r.1 + k - k, by omega⟩ : Fin k) = ⟨r.1, hr⟩ := Fin.ext (by simp)
    simp only [Equiv.Perm.mul_apply, swapPerm, permGluing, Equiv.coe_fn_mk, hr, ↓reduceDIte, hge,
      Fin.isLt, Fin.val_mk, harg]
  · have hlt : r.1 - k < k := by omega
    have hge : ¬ ((η₂ ⟨r.1 - k, by omega⟩ : ℕ) + k < k) := by omega
    simp only [Equiv.Perm.mul_apply, swapPerm, permGluing, Equiv.coe_fn_mk, hr, ↓reduceDIte, hlt,
      hge, Fin.val_mk, Nat.add_sub_cancel]

/-- For $k \ge 1$, the swap $\tau$ does not lie in $\mathfrak{S}_{k,k}$. -/
theorem swapPerm_notMem_youngSubgroup {k : ℕ} (hk : 1 ≤ k) : swapPerm k ∉ youngSubgroup k := by
  rw [mem_youngSubgroup_iff]; rintro ⟨η₁, η₂, h⟩
  have h0 := congr_arg (fun σ : Equiv.Perm (Fin (2 * k)) ↦ (σ ⟨0, by omega⟩ : ℕ)) h
  rw [permGluing_apply_lt η₁ η₂ hk, swapPerm_apply_lt hk] at h0
  have hlt := (η₁ ⟨0, hk⟩).isLt; simp only at h0; omega

/-- Composing `joinIdx u v` with `swapPerm k` swaps `u` and `v`. -/
theorem joinIdx_comp_swapPerm {V : Type*} {k : ℕ} (u v : Fin k → V) :
    joinIdx u v ∘ swapPerm k = joinIdx v u := by
  funext r; by_cases hr : (r : ℕ) < k
  · have hge : ¬ (r.1 + k < k) := by omega
    simp [joinIdx, swapPerm, hr, hge]
  · have hlt : r.1 - k < k := by omega
    simp [joinIdx, swapPerm, hr, hlt]

/-- Composing `joinIdx u v` with `permGluing η₁ η₂` acts separately on `u` and `v`. -/
theorem joinIdx_comp_permGluing {V : Type*} {k : ℕ} (u v : Fin k → V) (η₁ η₂ : Equiv.Perm (Fin k)) :
    joinIdx u v ∘ permGluing η₁ η₂ = joinIdx (u ∘ η₁) (v ∘ η₂) := by
  funext r; by_cases hr : (r : ℕ) < k
  · simp [joinIdx, permGluing, hr]
  · have hge : ¬ ((η₂ ⟨r.1 - k, by omega⟩ : ℕ) + k < k) := by omega
    simp [joinIdx, permGluing, hr, hge]

/-- Semidirect-product subgroup $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$. -/
def youngSwapSubgroup (k : ℕ) : Subgroup (Equiv.Perm (Fin (2 * k))) :=
  Subgroup.closure ((youngSubgroup k : Set _) ∪ {swapPerm k})

theorem mem_youngSwapSubgroup_iff (k : ℕ) (s : Equiv.Perm (Fin (2 * k))) :
    s ∈ youngSwapSubgroup k ↔
      ∃ (η₁ η₂ : Equiv.Perm (Fin k)) (b : Bool),
        s = permGluing η₁ η₂ * (if b then swapPerm k else 1) := by
  refine ⟨fun hs ↦ Subgroup.closure_induction (p := fun s _ ↦
      ∃ (η₁ η₂ : Equiv.Perm (Fin k)) (b : Bool),
        s = permGluing η₁ η₂ * (if b then swapPerm k else 1)) ?_ ?_ ?_ ?_ hs, ?_⟩
  · rintro x (hx | rfl)
    · obtain ⟨η₁, η₂, rfl⟩ := (mem_youngSubgroup_iff x).mp hx; exact ⟨η₁, η₂, false, by simp⟩
    · exact ⟨1, 1, true, by simp⟩
  · exact ⟨1, 1, false, by simp⟩
  · rintro x y _ _ ⟨η₁, η₂, b₁, rfl⟩ ⟨μ₁, μ₂, b₂, rfl⟩
    cases b₁ <;> cases b₂
    · exact ⟨η₁ * μ₁, η₂ * μ₂, false, by simp⟩
    · exact ⟨η₁ * μ₁, η₂ * μ₂, true, by simp [← mul_assoc]⟩
    · exact ⟨η₁ * μ₂, η₂ * μ₁, true, by
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [mul_assoc, swapPerm_conj_permGluing, ← mul_assoc, permGluing_mul]⟩
    · exact ⟨η₁ * μ₂, η₂ * μ₁, false, by
        simp only [↓reduceIte, Bool.false_eq_true, mul_one]
        rw [mul_assoc, ← mul_assoc (swapPerm k), swapPerm_conj_permGluing, mul_assoc,
          swapPerm_mul_self, mul_one, permGluing_mul]⟩
  · rintro x _ ⟨η₁, η₂, b, rfl⟩
    cases b
    · exact ⟨η₁⁻¹, η₂⁻¹, false, by simp⟩
    · exact ⟨η₂⁻¹, η₁⁻¹, true, by simp [mul_inv_rev, swapPerm_conj_permGluing]⟩
  · rintro ⟨η₁, η₂, b, rfl⟩
    have hy : permGluing η₁ η₂ ∈ youngSwapSubgroup k :=
      Subgroup.subset_closure (Or.inl ⟨(η₁, η₂), rfl⟩)
    have ht : swapPerm k ∈ youngSwapSubgroup k := Subgroup.subset_closure (Or.inr rfl)
    cases b <;> simpa using (by first | exact hy | exact mul_mem hy ht)

/-- Unique semidirect-product factorization of elements of
$\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$ for $k \ge 1$. -/
theorem youngSwapSubgroup_unique_factorization {k : ℕ} (hk : 1 ≤ k)
    {s : Equiv.Perm (Fin (2 * k))} (hs : s ∈ youngSwapSubgroup k) :
    ∃! p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × Bool,
      s = permGluing p.1 p.2.1 * (if p.2.2 then swapPerm k else 1) := by
  obtain ⟨η₁, η₂, b, rfl⟩ := (mem_youngSwapSubgroup_iff k s).mp hs
  refine ⟨(η₁, η₂, b), rfl, ?_⟩; rintro ⟨μ₁, μ₂, b'⟩ h
  have hb : b = b' := by
    by_contra hne
    have hswap : swapPerm k ∈ youngSubgroup k := by
      cases b <;> cases b'
      · exact absurd rfl hne
      · have h1 : permGluing η₁ η₂ = permGluing μ₁ μ₂ * swapPerm k := by simpa using h
        rw [← inv_mul_eq_iff_eq_mul] at h1
        rw [← h1, permGluing_inv, permGluing_mul]; exact ⟨(μ₁⁻¹ * η₁, μ₂⁻¹ * η₂), rfl⟩
      · have h1 : permGluing η₁ η₂ * swapPerm k = permGluing μ₁ μ₂ := by simpa using h
        rw [eq_inv_mul_of_mul_eq h1, permGluing_inv, permGluing_mul]
        exact ⟨(η₁⁻¹ * μ₁, η₂⁻¹ * μ₂), rfl⟩
      · exact absurd rfl hne
    exact swapPerm_notMem_youngSubgroup hk hswap
  subst hb
  have hgl : permGluing η₁ η₂ = permGluing μ₁ μ₂ := by
    cases b; · simpa using h
    · exact mul_right_cancel h
  have hinj : (η₁, η₂) = (μ₁, μ₂) := permGluingHom_injective k hgl
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hinj; rfl

/-- Order of $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$: $2 (k!)^2$ for $k \ge 1$. -/
theorem card_youngSwapSubgroup {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (youngSwapSubgroup k) = 2 * (k.factorial) ^ 2 := by
  let f : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × Bool → youngSwapSubgroup k :=
    fun p ↦ ⟨permGluing p.1 p.2.1 * (if p.2.2 then swapPerm k else 1),
      (mem_youngSwapSubgroup_iff k _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun p q hpq ↦ (youngSwapSubgroup_unique_factorization hk (f p).2).unique rfl
        (by simpa [f] using congrArg Subtype.val hpq),
      fun ⟨_, hs⟩ ↦ let ⟨p, hp, _⟩ := youngSwapSubgroup_unique_factorization hk hs
        ⟨p, Subtype.ext hp.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_prod,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_bool]; ring

/-- Index of $\mathfrak{S}_{k,k} \rtimes \langle \tau \rangle$ in $\mathfrak{S}_{2k}$ for
$k \ge 1$: $(2k)! / (2 (k!)^2)$. -/
theorem index_youngSwapSubgroup {k : ℕ} (hk : 1 ≤ k) :
    (youngSwapSubgroup k).index = (2 * k).factorial / (2 * (k.factorial) ^ 2) := by
  rw [(youngSwapSubgroup k).index_eq_card_div, card_youngSwapSubgroup hk, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Balanced tensor flattening $M_\sigma \in M_{N^k}(\mathbb{C})$ of an order-$2k$ tensor
$M : (\mathrm{Fin}(2k) \to \mathrm{Fin}\,N) \to \mathbb{C}$, defined by
`M_σ(i, j) = M(joinIdx i j ∘ σ)`. -/
def flattening {N k : ℕ} (M : (Fin (2 * k) → Fin N) → ℂ) (σ : Equiv.Perm (Fin (2 * k))) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  Matrix.of fun i j ↦ M (joinIdx i j ∘ σ)

@[simp] theorem flattening_apply {N k : ℕ} (M : (Fin (2 * k) → Fin N) → ℂ)
    (σ : Equiv.Perm (Fin (2 * k))) (i j : Fin k → Fin N) :
    flattening M σ i j = M (joinIdx i j ∘ σ) := by rw [flattening]; rfl

/-- Left multiplication by $\tau$ transposes the flattening: $M_{\tau \sigma} = M_\sigma^\top$. -/
theorem flattening_swapPerm_mul {N k : ℕ} (M : (Fin (2 * k) → Fin N) → ℂ)
    (σ : Equiv.Perm (Fin (2 * k))) :
    flattening M (swapPerm k * σ) = (flattening M σ)ᵀ := by
  ext i j; simp only [flattening_apply, Matrix.transpose_apply, Equiv.Perm.coe_mul]
  rw [show joinIdx i j ∘ (⇑(swapPerm k) ∘ ⇑σ) = (joinIdx i j ∘ swapPerm k) ∘ σ from rfl,
    joinIdx_comp_swapPerm]

end PermutationsAndFlattenings

end Papers.arxiv_2307_11439
