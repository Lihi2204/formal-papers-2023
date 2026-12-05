module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Schwartzentruber, Brigitte Pientka,
   "Semi-Automation of Meta-Theoretic Proofs in Beluga", arXiv:2311.10439,
   https://arxiv.org/abs/2311.10439, DOI: https://doi.org/10.4204/EPTCS.396.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10439.Canonical

/-!
# Index Renamings and Neutral Substitution for Contextual LF

This module provides index-renaming utilities (`shiftAt`, `dupAt`, `insertAt`, `RenCompat`) and
neutral substitution `nsubst*` (`[R / x]`, `main.tex:663`), which substitutes a neutral term for
an LF variable without triggering β-redexes, together with its renaming commutation, `etaExpand`
commutation, and canonicality preservation lemmas.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Helper Index Renamings and `RenCompat` -/

/-- Index renaming that skips index `k` (shifting indices `≥ k` up by `1`). -/
@[expose] def shiftAt (k : Nat) (i : Nat) : Nat :=
  if i < k then i else i + 1

/-- Index renaming that duplicates index `k` (mapping `k ↦ k` and `> k ↦ + 1`, skipping
`k + 1`). Used for canonical η-identity `[η(x̂) / x̂] B = B`. -/
@[expose] def dupAt (k : Nat) (i : Nat) : Nat :=
  if i < k then i else if i = k then k else i + 1

/-- Insert an element into a list at position `k` (clamping at the end). -/
@[expose] def insertAt {α : Type} : Nat → α → List α → List α
  | 0, x, xs => x :: xs
  | _ + 1, x, [] => [x]
  | k + 1, x, y :: ys => y :: insertAt k x ys

/-- Lifting `shiftAt k` yields `shiftAt (k + 1)`. -/
@[simp] theorem liftRen_shiftAt (k : Nat) : liftRen (shiftAt k) = shiftAt (k + 1) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftRen_succ, shiftAt]
    by_cases h : i < k
    · simp [h]
    · have h' : ¬ (i + 1 < k + 1) := by omega
      simp [h, h']

/-- `shiftAt 0` is `Nat.succ`. -/
@[simp] theorem shiftAt_zero : shiftAt 0 = Nat.succ := by
  funext i
  simp [shiftAt]

/-- Lifting `dupAt k` yields `dupAt (k + 1)`. -/
@[simp] theorem liftRen_dupAt (k : Nat) : liftRen (dupAt k) = dupAt (k + 1) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftRen_succ, dupAt]
    by_cases hlt : i < k
    · have hlt' : i + 1 < k + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : i = k
      · subst heq
        simp
      · have hlt' : ¬ (i + 1 < k + 1) := by omega
        simp [hlt, heq, hlt']

/-- `dupAt 0` equals `liftRen Nat.succ`. -/
@[simp] theorem dupAt_zero : dupAt 0 = liftRen Nat.succ := by
  funext i
  cases i <;> simp [dupAt]

/-- `liftRenN k ρ` fixes indices `< k`. -/
theorem liftRenN_lt {k i : Nat} (ρ : Nat → Nat) (h : i < k) : liftRenN k ρ i = i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftRenN_succ_eq, liftRen_succ]
      have := ih (i := i) (by omega)
      omega

/-- `liftRenN k ρ` shifts indices `≥ k` by applying `ρ` to `i - k`. -/
theorem liftRenN_ge {k i : Nat} (ρ : Nat → Nat) (h : k ≤ i) :
    liftRenN k ρ i = ρ (i - k) + k := by
  have h1 := congrFun (liftRen_shift k ρ) (i - k)
  simp only [Function.comp_apply] at h1
  have heq : i - k + k = i := Nat.sub_add_cancel h
  rw [heq] at h1
  exact h1

/-- Lookup in `insertAt k x xs` at an index `< k`. -/
theorem insertAt_getElem?_lt {α : Type} {k i : Nat} {x : α} {xs : List α}
    (h : i < k) (hk : k ≤ xs.length) : (insertAt k x xs)[i]? = xs[i]? := by
  induction k generalizing i xs with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [insertAt, List.getElem?_cons_succ]
        exact ih (by omega) (by simp at hk; omega)

/-- Lookup in `insertAt k x xs` at index `k`. -/
theorem insertAt_getElem?_eq {α : Type} {k : Nat} {x : α} {xs : List α}
    (hk : k ≤ xs.length) : (insertAt k x xs)[k]? = some x := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      simp only [insertAt, List.getElem?_cons_succ]
      exact ih (by simp at hk; omega)

/-- Lookup in `insertAt k x xs` at an index `> k`. -/
theorem insertAt_getElem?_gt {α : Type} {k i : Nat} {x : α} {xs : List α}
    (h : k < i) (hk : k ≤ xs.length) : (insertAt k x xs)[i]? = xs[i - 1]? := by
  induction k generalizing i xs with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rfl
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases i with
      | zero => omega
      | succ i =>
        simp only [insertAt, List.getElem?_cons_succ]
        have h' := ih (i := i) (by omega) (by simp at hk; omega)
        cases i with
        | zero => omega
        | succ j => simpa using h'

/-- `shiftAt k` is a skeleton renaming from `Γs` to `insertAt k α Γs`. -/
theorem skelRen_shiftAt {k : Nat} {α : SimpleTy} {Γs : List SimpleTy} (hk : k ≤ Γs.length) :
    SkelRen (shiftAt k) Γs (insertAt k α Γs) := by
  intro i β hi
  simp only [shiftAt]
  by_cases hlt : i < k
  · simp only [hlt, ite_true]
    rw [insertAt_getElem?_lt hlt hk]
    exact hi
  · simp only [hlt, ite_false]
    rw [insertAt_getElem?_gt (by omega) hk]
    simpa using hi

/-- Compatibility relation between LF renamings `ρ₁, ρ₂` and substitution targets `k, k'`,
ensuring `renLF ρ₁ (subst k s t) = subst k' (renLF ρ₁ s) (renLF ρ₂ t)`. -/
structure RenCompat (ρ₁ ρ₂ : Nat → Nat) (k k' : Nat) : Prop where
  /-- Target index `k` maps to `k'`. -/
  map_eq : ρ₂ k = k'
  /-- Indices `< k` map to `< k'` agreeing with `ρ₁`. -/
  map_lt : ∀ i, i < k → ρ₂ i < k' ∧ ρ₂ i = ρ₁ i
  /-- Indices `> k` map to `> k'` agreeing with `ρ₁` after decrementing. -/
  map_gt : ∀ i, k < i → k' < ρ₂ i ∧ ρ₂ i - 1 = ρ₁ (i - 1)

/-- Lifting preserves `RenCompat`. -/
theorem RenCompat.lift {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat} (h : RenCompat ρ₁ ρ₂ k k') :
    RenCompat (liftRen ρ₁) (liftRen ρ₂) (k + 1) (k' + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [h.map_eq]
  · intro i hi
    cases i with
    | zero => exact ⟨Nat.zero_lt_succ _, rfl⟩
    | succ i =>
      have ⟨hlt, heq⟩ := h.map_lt i (by omega)
      simp only [liftRen_succ]
      exact ⟨by omega, by omega⟩
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have ⟨hgt, heq⟩ := h.map_gt i (by omega)
      simp only [liftRen_succ]
      cases i with
      | zero => omega
      | succ j =>
        simp only [Nat.succ_sub_one] at heq
        change k' + 1 < ρ₂ (j + 1) + 1 ∧ ρ₂ (j + 1) = ρ₁ j + 1
        exact ⟨by omega, by omega⟩

/-- `RenCompat` for `liftRenN k ρ` and `liftRenN (k + 1) ρ`. -/
theorem RenCompat.liftN (ρ : Nat → Nat) (k : Nat) :
    RenCompat (liftRenN k ρ) (liftRenN (k + 1) ρ) k k := by
  refine ⟨?_, ?_, ?_⟩
  · exact liftRenN_lt ρ (Nat.lt_succ_self k)
  · intro i hi
    rw [liftRenN_lt ρ (Nat.lt_succ_of_lt hi), liftRenN_lt ρ hi]
    exact ⟨hi, rfl⟩
  · intro i hi
    rw [liftRenN_ge ρ (by omega), liftRenN_ge ρ (by omega)]
    have hsub : i - 1 - k = i - (k + 1) := by omega
    rw [hsub]
    exact ⟨by omega, by omega⟩

/-- `RenCompat` for `Nat.succ` shifting target `k` to `k + 1`. -/
theorem RenCompat.succ (k : Nat) : RenCompat Nat.succ Nat.succ k (k + 1) :=
  ⟨rfl, fun _ hi ↦ ⟨by omega, rfl⟩, fun _ hi ↦ ⟨by omega, by omega⟩⟩

/-- `RenCompat` for `shiftAt j` when `j ≤ k`. -/
theorem RenCompat.shiftAt_le {j k : Nat} (hjk : j ≤ k) :
    RenCompat (shiftAt j) (shiftAt j) k (k + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [shiftAt]
    have hnot : ¬ (k < j) := by omega
    simp [hnot]
  · intro i hi
    simp only [shiftAt]
    by_cases h : i < j
    · simp only [h, ite_true]
      exact ⟨by omega, trivial⟩
    · simp only [h, ite_false]
      exact ⟨by omega, trivial⟩
  · intro i hi
    simp only [shiftAt]
    have h1 : ¬ (i < j) := by omega
    have h2 : ¬ (i - 1 < j) := by omega
    simp only [h1, h2, ite_false]
    exact ⟨by omega, by omega⟩

/-! ## Neutral Substitution (`nsubst*`) -/

mutual
  /-- Substitute neutral term `r₀` for LF variable `k` in a neutral term, shifting indices `> k`
  down by `1`. -/
  @[expose] def nsubstNeut (k : Nat) (r₀ : Neutral) : Neutral → Neutral
    | .var i =>
        if i = k then r₀
        else if i > k then .var (i - 1)
        else .var i
    | .const c => .const c
    | .app r n => .app (nsubstNeut k r₀ r) (nsubstNorm k r₀ n)
    | .mvar u σ => .mvar u (nsubstSubst k r₀ σ)

  /-- Substitute neutral term `r₀` for LF variable `k` in a normal term. -/
  @[expose] def nsubstNorm (k : Nat) (r₀ : Neutral) : Normal → Normal
    | .neut r => .neut (nsubstNeut k r₀ r)
    | .lam body => .lam (nsubstNorm (k + 1) (renLFNeut Nat.succ r₀) body)

  /-- Substitute neutral term `r₀` for LF variable `k` in an LF substitution. -/
  @[expose] def nsubstSubst (k : Nat) (r₀ : Neutral) : LFSubst → LFSubst
    | .empty => .empty
    | .wk ψ => .wk ψ
    | .snoc σ m => .snoc (nsubstSubst k r₀ σ) (nsubstNorm k r₀ m)
end

/-- Substitute neutral term `r₀` for LF variable `k` in an atomic LF type. -/
@[expose] def nsubstAtom (k : Nat) (r₀ : Neutral) (P : Atom) : Atom :=
  ⟨P.head, P.args.map (nsubstNorm k r₀)⟩

/-- Substitute neutral term `r₀` for LF variable `k` in an LF type. -/
@[expose] def nsubstType (k : Nat) (r₀ : Neutral) : LFType → LFType
  | .atom P => .atom (nsubstAtom k r₀ P)
  | .imp a b => .imp (nsubstType k r₀ a) (nsubstType k r₀ b)
  | .pi a b => .pi (nsubstType k r₀ a) (nsubstType (k + 1) (renLFNeut Nat.succ r₀) b)

/-- Substitute neutral term `r₀` for LF variable `k` in an LF context entry. -/
@[expose] def nsubstEntry (k : Nat) (r₀ : Neutral) (e : LFEntry) : LFEntry :=
  ⟨e.kind, nsubstType k r₀ e.ty⟩

/-- Neutral substitution preserves simple type skeletons. -/
@[simp] theorem nsubstType_erase (k : Nat) (r₀ : Neutral) :
    ∀ A : LFType, (nsubstType k r₀ A).erase = A.erase
  | .atom _ => rfl
  | .imp a b => by
      simp [nsubstType, LFType.erase, nsubstType_erase k r₀ a, nsubstType_erase k r₀ b]
  | .pi a b => by
      simp [nsubstType, LFType.erase, nsubstType_erase k r₀ a,
        nsubstType_erase (k + 1) (renLFNeut Nat.succ r₀) b]

mutual
  /-- Neutral substitution at skipped index `k` cancels `renLFNeut (shiftAt k)`. -/
  theorem nsubstNeut_shiftAt (k : Nat) (r₀ : Neutral) :
      ∀ r : Neutral, nsubstNeut k r₀ (renLFNeut (shiftAt k) r) = r
    | .var i => by
        simp only [renLFNeut, nsubstNeut, shiftAt]
        by_cases hlt : i < k
        · have hne : ¬ (i = k) := by omega
          have hng : ¬ (i > k) := by omega
          simp [hlt, hne, hng]
        · have hne : ¬ (i + 1 = k) := by omega
          have hgt : i + 1 > k := by omega
          simp [hlt, hne, hgt]
    | .const _ => rfl
    | .app r n => by
        simp [renLFNeut, nsubstNeut, nsubstNeut_shiftAt k r₀ r, nsubstNorm_shiftAt k r₀ n]
    | .mvar _ σ => by simp [renLFNeut, nsubstNeut, nsubstSubst_shiftAt k r₀ σ]

  /-- Neutral substitution at skipped index `k` cancels `renLFNorm (shiftAt k)`. -/
  theorem nsubstNorm_shiftAt (k : Nat) (r₀ : Neutral) :
      ∀ m : Normal, nsubstNorm k r₀ (renLFNorm (shiftAt k) m) = m
    | .neut r => by simp [renLFNorm, nsubstNorm, nsubstNeut_shiftAt k r₀ r]
    | .lam body => by
        simp only [renLFNorm, nsubstNorm, liftRen_shiftAt]
        rw [nsubstNorm_shiftAt (k + 1) (renLFNeut Nat.succ r₀) body]

  /-- Neutral substitution at skipped index `k` cancels `renLFSubst (shiftAt k)`. -/
  theorem nsubstSubst_shiftAt (k : Nat) (r₀ : Neutral) :
      ∀ σ : LFSubst, nsubstSubst k r₀ (renLFSubst (shiftAt k) σ) = σ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by
        simp [renLFSubst, nsubstSubst, nsubstSubst_shiftAt k r₀ σ, nsubstNorm_shiftAt k r₀ m]
end

/-- Neutral substitution at skipped index `k` cancels `renLFAtom (shiftAt k)`. -/
theorem nsubstAtom_shiftAt (k : Nat) (r₀ : Neutral) (P : Atom) :
    nsubstAtom k r₀ (renLFAtom (shiftAt k) P) = P := by
  cases P with
  | mk h args =>
    simp only [nsubstAtom, renLFAtom_mk, List.map_map]
    congr 1
    induction args with
    | nil => rfl
    | cons m ms ih => simp [nsubstNorm_shiftAt, ih]

/-- Neutral substitution at skipped index `k` cancels `renLFType (shiftAt k)`. -/
theorem nsubstType_shiftAt (k : Nat) (r₀ : Neutral) :
    ∀ A : LFType, nsubstType k r₀ (renLFType (shiftAt k) A) = A
  | .atom P => by simp [renLFType, nsubstType, nsubstAtom_shiftAt]
  | .imp a b => by
      simp [renLFType, nsubstType, nsubstType_shiftAt k r₀ a, nsubstType_shiftAt k r₀ b]
  | .pi a b => by
      simp only [renLFType, nsubstType, liftRen_shiftAt]
      rw [nsubstType_shiftAt k r₀ a, nsubstType_shiftAt (k + 1) (renLFNeut Nat.succ r₀) b]

/-- Neutral substitution at index `0` cancels `shiftLFType 1`. -/
theorem nsubstType_shift1 (r₀ : Neutral) (A : LFType) :
    nsubstType 0 r₀ (shiftLFType 1 A) = A := by
  simpa [shiftLFType_eq, shiftAt_zero] using nsubstType_shiftAt 0 r₀ A

mutual
  /-- Meta renaming commutes with neutral substitution on neutral terms. -/
  theorem renMetaNeut_nsubstNeut (μ : Nat → Nat) (k : Nat) (r₀ : Neutral) :
      ∀ r : Neutral, renMetaNeut μ (nsubstNeut k r₀ r) =
        nsubstNeut k (renMetaNeut μ r₀) (renMetaNeut μ r)
    | .var i => by
        simp only [nsubstNeut, renMetaNeut]
        by_cases heq : i = k
        · simp [heq]
        · by_cases hgt : i > k
          · simp [heq, hgt, renMetaNeut]
          · simp [heq, hgt, renMetaNeut]
    | .const _ => rfl
    | .app r n => by
        simp [nsubstNeut, renMetaNeut, renMetaNeut_nsubstNeut μ k r₀ r,
          renMetaNorm_nsubstNorm μ k r₀ n]
    | .mvar _ σ => by simp [nsubstNeut, renMetaNeut, renMetaSubst_nsubstSubst μ k r₀ σ]

  /-- Meta renaming commutes with neutral substitution on normal terms. -/
  theorem renMetaNorm_nsubstNorm (μ : Nat → Nat) (k : Nat) (r₀ : Neutral) :
      ∀ m : Normal, renMetaNorm μ (nsubstNorm k r₀ m) =
        nsubstNorm k (renMetaNeut μ r₀) (renMetaNorm μ m)
    | .neut r => by simp [nsubstNorm, renMetaNorm, renMetaNeut_nsubstNeut μ k r₀ r]
    | .lam body => by
        simp only [nsubstNorm, renMetaNorm, renMetaNorm_nsubstNorm μ (k +
          1) (renLFNeut Nat.succ r₀)]
        rw [renLFNeut_renMetaNeut]

  /-- Meta renaming commutes with neutral substitution on LF substitutions. -/
  theorem renMetaSubst_nsubstSubst (μ : Nat → Nat) (k : Nat) (r₀ : Neutral) :
      ∀ σ : LFSubst, renMetaSubst μ (nsubstSubst k r₀ σ) =
        nsubstSubst k (renMetaNeut μ r₀) (renMetaSubst μ σ)
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by
        simp [nsubstSubst, renMetaSubst, renMetaSubst_nsubstSubst μ k r₀ σ,
          renMetaNorm_nsubstNorm μ k r₀ m]
end

/-- Meta renaming commutes with neutral substitution on atomic types. -/
theorem renMetaAtom_nsubstAtom (μ : Nat → Nat) (k : Nat) (r₀ : Neutral) (P : Atom) :
    renMetaAtom μ (nsubstAtom k r₀ P) = nsubstAtom k (renMetaNeut μ r₀) (renMetaAtom μ P) := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom_mk, nsubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renMetaNorm_nsubstNorm μ k r₀ m

/-- Meta renaming commutes with neutral substitution on LF types. -/
theorem renMetaLFType_nsubstType (μ : Nat → Nat) (k : Nat) (r₀ : Neutral) :
    ∀ A : LFType, renMetaLFType μ (nsubstType k r₀ A) =
      nsubstType k (renMetaNeut μ r₀) (renMetaLFType μ A)
  | .atom P => by simp [nsubstType, renMetaLFType, renMetaAtom_nsubstAtom]
  | .imp a b => by
      simp [nsubstType, renMetaLFType, renMetaLFType_nsubstType μ k r₀ a,
        renMetaLFType_nsubstType μ k r₀ b]
  | .pi a b => by
      simp only [nsubstType, renMetaLFType, renMetaLFType_nsubstType μ k r₀ a,
        renMetaLFType_nsubstType μ (k + 1) (renLFNeut Nat.succ r₀) b]
      rw [renLFNeut_renMetaNeut]

mutual
  /-- General LF renaming commutation with neutral substitution on neutral terms. -/
  theorem renLFNeut_nsubstNeut_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
      (hc : RenCompat ρ₁ ρ₂ k k') (r₀ : Neutral) :
      ∀ r : Neutral,
        renLFNeut ρ₁ (nsubstNeut k r₀ r) = nsubstNeut k' (renLFNeut ρ₁ r₀) (renLFNeut ρ₂ r)
    | .var i => by
        simp only [nsubstNeut, renLFNeut]
        by_cases heq : i = k
        · subst heq
          simp [hc.map_eq]
        · by_cases hgt : i > k
          · have ⟨hgt', hsub⟩ := hc.map_gt i hgt
            have hne' : ¬ (ρ₂ i = k') := by omega
            simp [heq, hgt, hne', hgt', renLFNeut, hsub]
          · have hlt : i < k := by omega
            have ⟨hlt', heq'⟩ := hc.map_lt i hlt
            have hne' : ¬ (ρ₂ i = k') := by omega
            have hng' : ¬ (ρ₂ i > k') := by omega
            simp only [heq, hgt, hne', hng', ite_false, renLFNeut]
            rw [heq']
    | .const _ => rfl
    | .app r n => by
        simp [nsubstNeut, renLFNeut, renLFNeut_nsubstNeut_compat hc r₀ r,
          renLFNorm_nsubstNorm_compat hc r₀ n]
    | .mvar _ σ => by simp [nsubstNeut, renLFNeut, renLFSubst_nsubstSubst_compat hc r₀ σ]

  /-- General LF renaming commutation with neutral substitution on normal terms. -/
  theorem renLFNorm_nsubstNorm_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
      (hc : RenCompat ρ₁ ρ₂ k k') (r₀ : Neutral) :
      ∀ m : Normal,
        renLFNorm ρ₁ (nsubstNorm k r₀ m) = nsubstNorm k' (renLFNeut ρ₁ r₀) (renLFNorm ρ₂ m)
    | .neut r => by simp [nsubstNorm, renLFNorm, renLFNeut_nsubstNeut_compat hc r₀ r]
    | .lam body => by
        simp only [nsubstNorm, renLFNorm]
        have hstep := renLFNorm_nsubstNorm_compat hc.lift (renLFNeut Nat.succ r₀) body
        have hr : renLFNeut (liftRen ρ₁) (renLFNeut Nat.succ r₀) =
            renLFNeut Nat.succ (renLFNeut ρ₁ r₀) := by
          rw [renLFNeut_comp, renLFNeut_comp, liftRen_succ_comp]
        simpa [hr] using hstep

  /-- General LF renaming commutation with neutral substitution on LF substitutions. -/
  theorem renLFSubst_nsubstSubst_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
      (hc : RenCompat ρ₁ ρ₂ k k') (r₀ : Neutral) :
      ∀ σ : LFSubst,
        renLFSubst ρ₁ (nsubstSubst k r₀ σ) = nsubstSubst k' (renLFNeut ρ₁ r₀) (renLFSubst ρ₂ σ)
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by
        simp [nsubstSubst, renLFSubst, renLFSubst_nsubstSubst_compat hc r₀ σ,
          renLFNorm_nsubstNorm_compat hc r₀ m]
end

/-- General LF renaming commutation with neutral substitution on atomic types. -/
theorem renLFAtom_nsubstAtom_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat ρ₁ ρ₂ k k') (r₀ : Neutral) (P : Atom) :
    renLFAtom ρ₁ (nsubstAtom k r₀ P) = nsubstAtom k' (renLFNeut ρ₁ r₀) (renLFAtom ρ₂ P) := by
  cases P with
  | mk h args =>
    simp only [renLFAtom_mk, nsubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renLFNorm_nsubstNorm_compat hc r₀ m

/-- General LF renaming commutation with neutral substitution on LF types. -/
theorem renLFType_nsubstType_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat ρ₁ ρ₂ k k') (r₀ : Neutral) :
    ∀ A : LFType,
      renLFType ρ₁ (nsubstType k r₀ A) = nsubstType k' (renLFNeut ρ₁ r₀) (renLFType ρ₂ A)
  | .atom P => by simp [nsubstType, renLFType, renLFAtom_nsubstAtom_compat hc]
  | .imp a b => by
      simp [nsubstType, renLFType, renLFType_nsubstType_compat hc r₀ a,
        renLFType_nsubstType_compat hc r₀ b]
  | .pi a b => by
      simp only [nsubstType, renLFType, renLFType_nsubstType_compat hc r₀ a]
      have hstep := renLFType_nsubstType_compat hc.lift (renLFNeut Nat.succ r₀) b
      have hr : renLFNeut (liftRen ρ₁) (renLFNeut Nat.succ r₀) =
          renLFNeut Nat.succ (renLFNeut ρ₁ r₀) := by
        rw [renLFNeut_comp, renLFNeut_comp, liftRen_succ_comp]
      simpa [hr] using hstep

/-- Neutral substitution commutes with canonical η-expansion. -/
theorem nsubstNorm_etaExpand (k : Nat) (r₀ : Neutral) :
    ∀ (α : SimpleTy) (r : Neutral),
      nsubstNorm k r₀ (etaExpand α r) = etaExpand α (nsubstNeut k r₀ r)
  | .base, _ => rfl
  | .arr α₁ α₂, r => by
      simp only [etaExpand, nsubstNorm, nsubstNorm_etaExpand (k + 1) (renLFNeut Nat.succ r₀) α₂,
        nsubstNeut]
      rw [← renLFNeut_nsubstNeut_compat (RenCompat.succ k) r₀ r]
      rw [nsubstNorm_etaExpand (k + 1) (renLFNeut Nat.succ r₀) α₁ (.var 0)]
      rfl

mutual
  /-- Neutral substitution preserves neutral canonicality. -/
  theorem CanonNeut.nsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
      {Γs : List SimpleTy} {k : Nat} {r₀ r : Neutral} {α β : SimpleTy}
      (hk : k ≤ Γs.length) (hr₀ : CanonNeut sig Δ b Γs r₀ α) :
      CanonNeut sig Δ b (insertAt k α Γs) r β → CanonNeut sig Δ b Γs (nsubstNeut k r₀ r) β
    | .var hi => by
        simp only [nsubstNeut]
        rename_i i
        by_cases heq : i = k
        · subst heq
          simp only [ite_true]
          rw [insertAt_getElem?_eq hk] at hi
          injection hi with hα
          subst hα
          exact hr₀
        · by_cases hgt : i > k
          · simp only [heq, hgt, ite_false, ite_true]
            rw [insertAt_getElem?_gt hgt hk] at hi
            exact .var hi
          · simp only [heq, hgt, ite_false]
            rw [insertAt_getElem?_lt (by omega) hk] at hi
            exact .var hi
    | .const hc => .const hc
    | .app hr hn => .app (CanonNeut.nsubst hk hr₀ hr) (CanonNorm.nsubst hk hr₀ hn)
    | .mvar hu hσ => .mvar hu (CanonSubst.nsubst hk hr₀ hσ)

  /-- Neutral substitution preserves normal canonicality. -/
  theorem CanonNorm.nsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
      {Γs : List SimpleTy} {k : Nat} {r₀ : Neutral} {m : Normal} {α β : SimpleTy}
      (hk : k ≤ Γs.length) (hr₀ : CanonNeut sig Δ b Γs r₀ α) :
      CanonNorm sig Δ b (insertAt k α Γs) m β → CanonNorm sig Δ b Γs (nsubstNorm k r₀ m) β
    | .neut hr => .neut (CanonNeut.nsubst hk hr₀ hr)
    | .lam hm =>
        .lam (CanonNorm.nsubst (by simp; omega)
          (hr₀.renLF (fun _ h ↦ h) (fun _ _ h ↦ h)) hm)

  /-- Neutral substitution preserves substitution canonicality. -/
  theorem CanonSubst.nsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
      {Γs : List SimpleTy} {k : Nat} {r₀ : Neutral} {σ : LFSubst} {Φb : LFBase}
      {skels : List SimpleTy} {α : SimpleTy}
      (hk : k ≤ Γs.length) (hr₀ : CanonNeut sig Δ b Γs r₀ α) :
      CanonSubst sig Δ b (insertAt k α Γs) σ Φb skels →
      CanonSubst sig Δ b Γs (nsubstSubst k r₀ σ) Φb skels
    | .empty => .empty
    | .wk h hG => .wk h hG
    | .snoc hσ hm => .snoc (CanonSubst.nsubst hk hr₀ hσ) (CanonNorm.nsubst hk hr₀ hm)
end

/-! ## Public Semantic API Lemmas -/

/-- `shiftAt k i = i` when `i < k`. -/
theorem shiftAt_of_lt {k i : Nat} (h : i < k) : shiftAt k i = i := by
  simp [shiftAt, h]

/-- `shiftAt k i = i + 1` when `k ≤ i`. -/
theorem shiftAt_of_ge {k i : Nat} (h : k ≤ i) : shiftAt k i = i + 1 := by
  have hlt : ¬ (i < k) := by omega
  simp [shiftAt, hlt]

/-- `dupAt k i = i` when `i < k`. -/
theorem dupAt_of_lt {k i : Nat} (h : i < k) : dupAt k i = i := by
  simp [dupAt, h]

/-- `dupAt k k = k`. -/
theorem dupAt_of_eq (k : Nat) : dupAt k k = k := by
  simp [dupAt]

/-- `dupAt k i = i + 1` when `k < i`. -/
theorem dupAt_of_gt {k i : Nat} (h : k < i) : dupAt k i = i + 1 := by
  have h1 : ¬ (i < k) := by omega
  have h2 : ¬ (i = k) := by omega
  simp [dupAt, h1, h2]

/-- Neutral substitution on an atomic type `⟨h, args⟩`. -/
@[simp] theorem nsubstAtom_mk (k : Nat) (r₀ : Neutral) (h : Nat) (args : List Normal) :
    nsubstAtom k r₀ ⟨h, args⟩ = ⟨h, args.map (nsubstNorm k r₀)⟩ := rfl

/-- Neutral substitution on `.atom`. -/
@[simp] theorem nsubstType_atom (k : Nat) (r₀ : Neutral) (P : Atom) :
    nsubstType k r₀ (.atom P) = .atom (nsubstAtom k r₀ P) := rfl

/-- Neutral substitution on `.imp`. -/
@[simp] theorem nsubstType_imp (k : Nat) (r₀ : Neutral) (A B : LFType) :
    nsubstType k r₀ (.imp A B) = .imp (nsubstType k r₀ A) (nsubstType k r₀ B) := rfl

/-- Neutral substitution on `.pi`. -/
@[simp] theorem nsubstType_pi (k : Nat) (r₀ : Neutral) (A B : LFType) :
    nsubstType k r₀ (.pi A B) =
      .pi (nsubstType k r₀ A) (nsubstType (k + 1) (renLFNeut Nat.succ r₀) B) := rfl

/-- Neutral substitution on an LF context entry. -/
@[simp] theorem nsubstEntry_mk (k : Nat) (r₀ : Neutral) (kd : EntryKind) (A : LFType) :
    nsubstEntry k r₀ ⟨kd, A⟩ = ⟨kd, nsubstType k r₀ A⟩ := rfl

end Papers.arxiv_2311_10439
