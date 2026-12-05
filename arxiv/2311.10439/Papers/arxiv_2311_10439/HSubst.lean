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

public import Papers.arxiv_2311_10439.Subst

/-!
# Hereditary Single Substitution for Contextual LF

This module defines hereditary single substitution `hsubst*` (`[M / x̂]^α`, `main.tex:473`) by
lexicographic structural recursion on `(α.size, sizeOf t)`, and proves:

- Cancellation on shifted terms (`hsubst*_shiftAt`),
- Commutation with meta renamings (`renMeta*_hsubst*`), LF renamings (`renLF*_hsubst*_compat`),
  and neutral substitution (`nsubst*_hsubst*`),
- Preservation of canonical η-longness (`Canon*.hsubst`),
- Canonical η-identity theorems (`hsubstNorm_of_etaExpand`, `hsubstType_etaExpand_zero`).
-/

public section

namespace Papers.arxiv_2311_10439

/-- Result of hereditary substitution into a neutral term at skeleton `α`: either a neutral term
(head variable was not substituted) or a reduced normal term carrying a sub-skeleton `β` with
`β.size ≤ α.size`. -/
inductive HRes (α : SimpleTy) where
  /-- Head variable was not the target; term remains neutral. -/
  | neut (r : Neutral) : HRes α
  /-- Head variable was the target; term reduced to normal `m` at sub-skeleton `β`. -/
  | norm (m : Normal) (β : SimpleTy) (hle : β.size ≤ α.size) : HRes α

/-- Extract the normal term from an `HRes`. -/
@[expose] def HRes.toNorm {α : SimpleTy} : HRes α → Normal
  | .neut r => .neut r
  | .norm m _ _ => m

/-- Map an LF renaming across an `HRes`. -/
@[expose] def HRes.mapRenLF {α : SimpleTy} (ρ : Nat → Nat) : HRes α → HRes α
  | .neut r => .neut (renLFNeut ρ r)
  | .norm m β hle => .norm (renLFNorm ρ m) β hle

/-- Map a meta renaming across an `HRes`. -/
@[expose] def HRes.mapRenMeta {α : SimpleTy} (μ : Nat → Nat) : HRes α → HRes α
  | .neut r => .neut (renMetaNeut μ r)
  | .norm m β hle => .norm (renMetaNorm μ m) β hle

/-- Map neutral substitution across an `HRes`. -/
@[expose] def HRes.mapNSubst {α : SimpleTy} (j : Nat) (r₀ : Neutral) : HRes α → HRes α
  | .neut r => .neut (nsubstNeut j r₀ r)
  | .norm m β hle => .norm (nsubstNorm j r₀ m) β hle

mutual
  /-- Hereditary substitution `[m₀ / k]^α` into a neutral term `r`. -/
  @[expose] def hsubstNeut (α : SimpleTy) (k : Nat) (m₀ : Normal) (r : Neutral) : HRes α :=
    match r with
    | .var i =>
        if i = k then .norm m₀ α (Nat.le_refl _)
        else if i > k then .neut (.var (i - 1))
        else .neut (.var i)
    | .const c => .neut (.const c)
    | .mvar u σ => .neut (.mvar u (hsubstSubst α k m₀ σ))
    | .app r₁ n =>
        let n' := hsubstNorm α k m₀ n
        match hsubstNeut α k m₀ r₁ with
        | .neut r₁' => .neut (.app r₁' n')
        | .norm (.lam body) (.arr α₁ α₂) hle =>
            have hα₁ : α₁.size < α.size := by simp [SimpleTy.size] at hle; omega
            .norm (hsubstNorm α₁ 0 n' body) α₂ (by simp [SimpleTy.size] at hle; omega)
        | .norm (.neut r₁') (.arr _ α₂) hle =>
            .norm (.neut (.app r₁' n')) α₂ (by simp [SimpleTy.size] at hle; omega)
        | .norm _ .base _ => .neut (.const 0)
  termination_by (α.size, sizeOf r)

  /-- Hereditary substitution `[m₀ / k]^α` into a normal term `m`. -/
  @[expose] def hsubstNorm (α : SimpleTy) (k : Nat) (m₀ : Normal) (m : Normal) : Normal :=
    match m with
    | .neut r => (hsubstNeut α k m₀ r).toNorm
    | .lam body => .lam (hsubstNorm α (k + 1) (renLFNorm Nat.succ m₀) body)
  termination_by (α.size, sizeOf m)

  /-- Hereditary substitution `[m₀ / k]^α` into an LF substitution `σ`. -/
  @[expose] def hsubstSubst (α : SimpleTy) (k : Nat) (m₀ : Normal) (σ : LFSubst) : LFSubst :=
    match σ with
    | .empty => .empty
    | .wk ψ => .wk ψ
    | .snoc σ₁ m => .snoc (hsubstSubst α k m₀ σ₁) (hsubstNorm α k m₀ m)
  termination_by (α.size, sizeOf σ)
end

/-- Hereditary substitution `[m₀ / k]^α` into an atomic LF type `P`. -/
@[expose] def hsubstAtom (α : SimpleTy) (k : Nat) (m₀ : Normal) (P : Atom) : Atom :=
  ⟨P.head, P.args.map (hsubstNorm α k m₀)⟩

/-- Hereditary substitution `[m₀ / k]^α` into an LF type `A`. -/
@[expose] def hsubstType (α : SimpleTy) (k : Nat) (m₀ : Normal) : LFType → LFType
  | .atom P => .atom (hsubstAtom α k m₀ P)
  | .imp a b => .imp (hsubstType α k m₀ a) (hsubstType α k m₀ b)
  | .pi a b => .pi (hsubstType α k m₀ a) (hsubstType α (k + 1) (renLFNorm Nat.succ m₀) b)

/-- Hereditary substitution preserves simple type skeletons. -/
@[simp] theorem hsubstType_erase (α : SimpleTy) (k : Nat) (m₀ : Normal) :
    ∀ A : LFType, (hsubstType α k m₀ A).erase = A.erase
  | .atom _ => rfl
  | .imp a b => by
      simp [hsubstType, LFType.erase, hsubstType_erase α k m₀ a, hsubstType_erase α k m₀ b]
  | .pi a b => by
      simp [hsubstType, LFType.erase, hsubstType_erase α k m₀ a,
        hsubstType_erase α (k + 1) (renLFNorm Nat.succ m₀) b]

mutual
  /-- Hereditary substitution at skipped index `k` cancels `renLFNeut (shiftAt k)`. -/
  theorem hsubstNeut_shiftAt (α : SimpleTy) (k : Nat) (m₀ : Normal) :
      ∀ r : Neutral, hsubstNeut α k m₀ (renLFNeut (shiftAt k) r) = .neut r
    | .var i => by
        rw [renLFNeut, hsubstNeut]
        simp only [shiftAt]
        by_cases hlt : i < k
        · have hne : ¬ (i = k) := by omega
          have hng : ¬ (i > k) := by omega
          simp [hlt, hne, hng]
        · have hne : ¬ (i + 1 = k) := by omega
          have hgt : i + 1 > k := by omega
          simp [hlt, hne, hgt]
    | .const _ => by rw [renLFNeut, hsubstNeut]
    | .app r n => by
        rw [renLFNeut, hsubstNeut, hsubstNeut_shiftAt α k m₀ r, hsubstNorm_shiftAt α k m₀ n]
    | .mvar _ σ => by rw [renLFNeut, hsubstNeut, hsubstSubst_shiftAt α k m₀ σ]

  /-- Hereditary substitution at skipped index `k` cancels `renLFNorm (shiftAt k)`. -/
  theorem hsubstNorm_shiftAt (α : SimpleTy) (k : Nat) (m₀ : Normal) :
      ∀ m : Normal, hsubstNorm α k m₀ (renLFNorm (shiftAt k) m) = m
    | .neut r => by rw [renLFNorm, hsubstNorm, hsubstNeut_shiftAt α k m₀ r]; rfl
    | .lam body => by
        rw [renLFNorm, hsubstNorm, liftRen_shiftAt,
          hsubstNorm_shiftAt α (k + 1) (renLFNorm Nat.succ m₀) body]

  /-- Hereditary substitution at skipped index `k` cancels `renLFSubst (shiftAt k)`. -/
  theorem hsubstSubst_shiftAt (α : SimpleTy) (k : Nat) (m₀ : Normal) :
      ∀ σ : LFSubst, hsubstSubst α k m₀ (renLFSubst (shiftAt k) σ) = σ
    | .empty => by rw [renLFSubst, hsubstSubst]
    | .wk _ => by rw [renLFSubst, hsubstSubst]
    | .snoc σ m => by
        rw [renLFSubst, hsubstSubst, hsubstSubst_shiftAt α k m₀ σ, hsubstNorm_shiftAt α k m₀ m]
end

/-! ## Meta Renaming Commutation -/

section RenMetaStep

mutual
  private theorem renMeta_hsubstNeut_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ μ k m₀ m, renMetaNorm μ (hsubstNorm α₁ k m₀ m) =
          hsubstNorm α₁ k (renMetaNorm μ m₀) (renMetaNorm μ m))
      (μ : Nat → Nat) (k : Nat) (m₀ : Normal) :
      ∀ r : Neutral,
        (hsubstNeut α k m₀ r).mapRenMeta μ =
          hsubstNeut α k (renMetaNorm μ m₀) (renMetaNeut μ r)
    | .var i => by
        rw [renMetaNeut, hsubstNeut, hsubstNeut]
        by_cases heq : i = k
        · simp [heq, HRes.mapRenMeta]
        · by_cases hgt : i > k
          · simp [heq, hgt, HRes.mapRenMeta, renMetaNeut]
          · simp [heq, hgt, HRes.mapRenMeta, renMetaNeut]
    | .const _ => by rw [renMetaNeut, hsubstNeut, hsubstNeut]; rfl
    | .mvar _ σ => by
        rw [renMetaNeut, hsubstNeut, hsubstNeut]
        simp only [HRes.mapRenMeta, renMetaNeut]
        rw [renMeta_hsubstSubst_step n α hle ih μ k m₀ σ]
    | .app r₁ arg => by
        rw [renMetaNeut, hsubstNeut, hsubstNeut]
        rw [← renMeta_hsubstNorm_step n α hle ih μ k m₀ arg,
          ← renMeta_hsubstNeut_step n α hle ih μ k m₀ r₁]
        cases hsubstNeut α k m₀ r₁ with
        | neut _ => rfl
        | norm m' β hβ =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [HRes.mapRenMeta, renMetaNorm]
              have hα₁ : α₁.size ≤ n := by simp [SimpleTy.size] at hβ; omega
              rw [ih α₁ hα₁ μ 0 (hsubstNorm α k m₀ arg) body]

  private theorem renMeta_hsubstNorm_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ μ k m₀ m, renMetaNorm μ (hsubstNorm α₁ k m₀ m) =
          hsubstNorm α₁ k (renMetaNorm μ m₀) (renMetaNorm μ m))
      (μ : Nat → Nat) (k : Nat) (m₀ : Normal) :
      ∀ m : Normal,
        renMetaNorm μ (hsubstNorm α k m₀ m) =
          hsubstNorm α k (renMetaNorm μ m₀) (renMetaNorm μ m)
    | .neut r => by
        rw [renMetaNorm, hsubstNorm, hsubstNorm,
          ← renMeta_hsubstNeut_step n α hle ih μ k m₀ r]
        cases hsubstNeut α k m₀ r <;> rfl
    | .lam body => by
        rw [renMetaNorm, hsubstNorm, hsubstNorm, renMetaNorm,
          renMeta_hsubstNorm_step n α hle ih μ (k + 1) (renLFNorm Nat.succ m₀) body,
          renLFNorm_renMetaNorm]

  private theorem renMeta_hsubstSubst_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ μ k m₀ m, renMetaNorm μ (hsubstNorm α₁ k m₀ m) =
          hsubstNorm α₁ k (renMetaNorm μ m₀) (renMetaNorm μ m))
      (μ : Nat → Nat) (k : Nat) (m₀ : Normal) :
      ∀ σ : LFSubst,
        renMetaSubst μ (hsubstSubst α k m₀ σ) =
          hsubstSubst α k (renMetaNorm μ m₀) (renMetaSubst μ σ)
    | .empty => by rw [renMetaSubst, hsubstSubst, hsubstSubst]; rfl
    | .wk _ => by rw [renMetaSubst, hsubstSubst, hsubstSubst]; rfl
    | .snoc σ₁ m => by
        rw [renMetaSubst, hsubstSubst, hsubstSubst, renMetaSubst,
          renMeta_hsubstSubst_step n α hle ih μ k m₀ σ₁,
          renMeta_hsubstNorm_step n α hle ih μ k m₀ m]
end

end RenMetaStep

private theorem renMeta_hsubstNorm_aux :
    ∀ (n : Nat) (α : SimpleTy), α.size ≤ n →
      ∀ μ k m₀ m, renMetaNorm μ (hsubstNorm α k m₀ m) =
        hsubstNorm α k (renMetaNorm μ m₀) (renMetaNorm μ m)
  | 0, α, hle => by cases α <;> simp [SimpleTy.size] at hle
  | n + 1, α, hle => renMeta_hsubstNorm_step n α hle (renMeta_hsubstNorm_aux n)

/-- Meta renaming commutes with hereditary substitution on normal terms. -/
theorem renMetaNorm_hsubstNorm (μ : Nat → Nat) (α : SimpleTy) (k : Nat) (m₀ m : Normal) :
    renMetaNorm μ (hsubstNorm α k m₀ m) = hsubstNorm α k (renMetaNorm μ m₀) (renMetaNorm μ m) :=
  renMeta_hsubstNorm_aux α.size α (Nat.le_refl _) μ k m₀ m

/-- Meta renaming commutes with hereditary substitution on atomic types. -/
theorem renMetaAtom_hsubstAtom (μ : Nat → Nat) (α : SimpleTy) (k : Nat) (m₀ : Normal)
    (P : Atom) :
    renMetaAtom μ (hsubstAtom α k m₀ P) = hsubstAtom α k (renMetaNorm μ m₀) (renMetaAtom μ P) := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom_mk, hsubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renMetaNorm_hsubstNorm μ α k m₀ m

/-- Meta renaming commutes with hereditary substitution on LF types. -/
theorem renMetaLFType_hsubstType (μ : Nat → Nat) (α : SimpleTy) (k : Nat) (m₀ : Normal) :
    ∀ A : LFType,
      renMetaLFType μ (hsubstType α k m₀ A) =
        hsubstType α k (renMetaNorm μ m₀) (renMetaLFType μ A)
  | .atom P => by simp [hsubstType, renMetaLFType, renMetaAtom_hsubstAtom]
  | .imp a b => by
      simp [hsubstType, renMetaLFType, renMetaLFType_hsubstType μ α k m₀ a,
        renMetaLFType_hsubstType μ α k m₀ b]
  | .pi a b => by
      simp only [hsubstType, renMetaLFType, renMetaLFType_hsubstType μ α k m₀ a,
        renMetaLFType_hsubstType μ α (k + 1) (renLFNorm Nat.succ m₀) b]
      rw [renLFNorm_renMetaNorm]

/-! ## LF Renaming Commutation -/

section RenLFStep

mutual
  private theorem renLF_hsubstNeut_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {ρ₁ ρ₂ k k'}, RenCompat ρ₁ ρ₂ k k' → ∀ m₀ m,
          renLFNorm ρ₁ (hsubstNorm α₁ k m₀ m) =
            hsubstNorm α₁ k' (renLFNorm ρ₁ m₀) (renLFNorm ρ₂ m))
      {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat} (hc : RenCompat ρ₁ ρ₂ k k') (m₀ : Normal) :
      ∀ r : Neutral,
        (hsubstNeut α k m₀ r).mapRenLF ρ₁ =
          hsubstNeut α k' (renLFNorm ρ₁ m₀) (renLFNeut ρ₂ r)
    | .var i => by
        rw [renLFNeut, hsubstNeut, hsubstNeut]
        by_cases heq : i = k
        · subst heq
          simp [hc.map_eq, HRes.mapRenLF]
        · by_cases hgt : i > k
          · have ⟨hgt', hsub⟩ := hc.map_gt i hgt
            have hne' : ¬ (ρ₂ i = k') := by omega
            simp [heq, hgt, hne', hgt', HRes.mapRenLF, renLFNeut, hsub]
          · have hlt : i < k := by omega
            have ⟨hlt', heq'⟩ := hc.map_lt i hlt
            have hne' : ¬ (ρ₂ i = k') := by omega
            have hng' : ¬ (ρ₂ i > k') := by omega
            simp only [heq, hgt, hne', hng', ite_false, HRes.mapRenLF, renLFNeut]
            rw [heq']
    | .const _ => by rw [renLFNeut, hsubstNeut, hsubstNeut]; rfl
    | .mvar _ σ => by
        rw [renLFNeut, hsubstNeut, hsubstNeut]
        simp only [HRes.mapRenLF, renLFNeut]
        rw [renLF_hsubstSubst_step n α hle ih hc m₀ σ]
    | .app r₁ arg => by
        rw [renLFNeut, hsubstNeut, hsubstNeut]
        rw [← renLF_hsubstNorm_step n α hle ih hc m₀ arg,
          ← renLF_hsubstNeut_step n α hle ih hc m₀ r₁]
        cases hsubstNeut α k m₀ r₁ with
        | neut _ => rfl
        | norm m' β hβ =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [HRes.mapRenLF, renLFNorm]
              have hα₁ : α₁.size ≤ n := by simp [SimpleTy.size] at hβ; omega
              have hc0 : RenCompat ρ₁ (liftRen ρ₁) 0 0 := RenCompat.liftN ρ₁ 0
              rw [ih α₁ hα₁ hc0 (hsubstNorm α k m₀ arg) body]

  private theorem renLF_hsubstNorm_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {ρ₁ ρ₂ k k'}, RenCompat ρ₁ ρ₂ k k' → ∀ m₀ m,
          renLFNorm ρ₁ (hsubstNorm α₁ k m₀ m) =
            hsubstNorm α₁ k' (renLFNorm ρ₁ m₀) (renLFNorm ρ₂ m))
      {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat} (hc : RenCompat ρ₁ ρ₂ k k') (m₀ : Normal) :
      ∀ m : Normal,
        renLFNorm ρ₁ (hsubstNorm α k m₀ m) =
          hsubstNorm α k' (renLFNorm ρ₁ m₀) (renLFNorm ρ₂ m)
    | .neut r => by
        rw [renLFNorm, hsubstNorm, hsubstNorm,
          ← renLF_hsubstNeut_step n α hle ih hc m₀ r]
        cases hsubstNeut α k m₀ r <;> rfl
    | .lam body => by
        rw [renLFNorm, hsubstNorm, hsubstNorm, renLFNorm]
        have hstep := renLF_hsubstNorm_step n α hle ih hc.lift (renLFNorm Nat.succ m₀) body
        have hm : renLFNorm (liftRen ρ₁) (renLFNorm Nat.succ m₀) =
            renLFNorm Nat.succ (renLFNorm ρ₁ m₀) := by
          rw [renLFNorm_comp, renLFNorm_comp, liftRen_succ_comp]
        simpa [hm] using hstep

  private theorem renLF_hsubstSubst_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {ρ₁ ρ₂ k k'}, RenCompat ρ₁ ρ₂ k k' → ∀ m₀ m,
          renLFNorm ρ₁ (hsubstNorm α₁ k m₀ m) =
            hsubstNorm α₁ k' (renLFNorm ρ₁ m₀) (renLFNorm ρ₂ m))
      {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat} (hc : RenCompat ρ₁ ρ₂ k k') (m₀ : Normal) :
      ∀ σ : LFSubst,
        renLFSubst ρ₁ (hsubstSubst α k m₀ σ) =
          hsubstSubst α k' (renLFNorm ρ₁ m₀) (renLFSubst ρ₂ σ)
    | .empty => by rw [renLFSubst, hsubstSubst, hsubstSubst]; rfl
    | .wk _ => by rw [renLFSubst, hsubstSubst, hsubstSubst]; rfl
    | .snoc σ₁ m => by
        rw [renLFSubst, hsubstSubst, hsubstSubst, renLFSubst,
          renLF_hsubstSubst_step n α hle ih hc m₀ σ₁,
          renLF_hsubstNorm_step n α hle ih hc m₀ m]
end

end RenLFStep

private theorem renLF_hsubstNorm_aux :
    ∀ (n : Nat) (α : SimpleTy), α.size ≤ n →
      ∀ {ρ₁ ρ₂ k k'}, RenCompat ρ₁ ρ₂ k k' → ∀ m₀ m,
        renLFNorm ρ₁ (hsubstNorm α k m₀ m) =
          hsubstNorm α k' (renLFNorm ρ₁ m₀) (renLFNorm ρ₂ m)
  | 0, α, hle => by cases α <;> simp [SimpleTy.size] at hle
  | n + 1, α, hle => renLF_hsubstNorm_step n α hle (renLF_hsubstNorm_aux n)

/-- General LF renaming commutation with hereditary substitution on neutral terms. -/
theorem renLFNeut_hsubstNeut_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat ρ₁ ρ₂ k k') (α : SimpleTy) (m₀ : Normal) (r : Neutral) :
    (hsubstNeut α k m₀ r).mapRenLF ρ₁ = hsubstNeut α k' (renLFNorm ρ₁ m₀) (renLFNeut ρ₂ r) := by
  cases h : α.size with
  | zero => cases α <;> simp at h
  | succ n => exact renLF_hsubstNeut_step n α (by omega) (renLF_hsubstNorm_aux n) hc m₀ r

/-- General LF renaming commutation with hereditary substitution on normal terms. -/
theorem renLFNorm_hsubstNorm_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat ρ₁ ρ₂ k k') (α : SimpleTy) (m₀ m : Normal) :
    renLFNorm ρ₁ (hsubstNorm α k m₀ m) = hsubstNorm α k' (renLFNorm ρ₁ m₀) (renLFNorm ρ₂ m) :=
  renLF_hsubstNorm_aux α.size α (Nat.le_refl _) hc m₀ m

/-- General LF renaming commutation with hereditary substitution on atomic types. -/
theorem renLFAtom_hsubstAtom_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat ρ₁ ρ₂ k k') (α : SimpleTy) (m₀ : Normal) (P : Atom) :
    renLFAtom ρ₁ (hsubstAtom α k m₀ P) = hsubstAtom α k' (renLFNorm ρ₁ m₀) (renLFAtom ρ₂ P) := by
  cases P with
  | mk h args =>
    simp only [renLFAtom_mk, hsubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renLFNorm_hsubstNorm_compat hc α m₀ m

/-- General LF renaming commutation with hereditary substitution on LF types. -/
theorem renLFType_hsubstType_compat {ρ₁ ρ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat ρ₁ ρ₂ k k') (α : SimpleTy) (m₀ : Normal) :
    ∀ A : LFType,
      renLFType ρ₁ (hsubstType α k m₀ A) =
        hsubstType α k' (renLFNorm ρ₁ m₀) (renLFType ρ₂ A)
  | .atom P => by simp [hsubstType, renLFType, renLFAtom_hsubstAtom_compat hc]
  | .imp a b => by
      simp [hsubstType, renLFType, renLFType_hsubstType_compat hc α m₀ a,
        renLFType_hsubstType_compat hc α m₀ b]
  | .pi a b => by
      simp only [hsubstType, renLFType, renLFType_hsubstType_compat hc α m₀ a]
      have hstep := renLFType_hsubstType_compat hc.lift α (renLFNorm Nat.succ m₀) b
      have hm : renLFNorm (liftRen ρ₁) (renLFNorm Nat.succ m₀) =
          renLFNorm Nat.succ (renLFNorm ρ₁ m₀) := by
        rw [renLFNorm_comp, renLFNorm_comp, liftRen_succ_comp]
      simpa [hm] using hstep

/-! ## Neutral-Hereditary Substitution Commutation -/

section NSubstStep

mutual
  private theorem nsubst_hsubstNeut_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {j k : Nat}, k ≤ j → ∀ r₀ m₀ m,
          nsubstNorm j r₀ (hsubstNorm α₁ k m₀ m) =
            hsubstNorm α₁ k (nsubstNorm j r₀ m₀) (nsubstNorm (j + 1) (renLFNeut (shiftAt k) r₀) m))
      {j k : Nat} (hkj : k ≤ j) (r₀ : Neutral) (m₀ : Normal) :
      ∀ r : Neutral,
        (hsubstNeut α k m₀ r).mapNSubst j r₀ =
          hsubstNeut α k (nsubstNorm j r₀ m₀) (nsubstNeut (j + 1) (renLFNeut (shiftAt k) r₀) r)
    | .var i => by
        rw [nsubstNeut, hsubstNeut]
        by_cases hlt : i < k
        · have h1 : ¬ (i = k) := by omega
          have h2 : ¬ (i > k) := by omega
          have h3 : ¬ (i = j + 1) := by omega
          have h4 : ¬ (i > j + 1) := by omega
          have h5 : ¬ (i = j) := by omega
          have h6 : ¬ (i > j) := by omega
          simp [h1, h2, h3, h4, h5, h6, hsubstNeut, HRes.mapNSubst, nsubstNeut]
        · by_cases heq : i = k
          · subst heq
            have h3 : ¬ (i = j + 1) := by omega
            have h4 : ¬ (i > j + 1) := by omega
            simp [h3, h4, hsubstNeut, HRes.mapNSubst]
          · by_cases hmid : i < j + 1
            · have h2 : i > k := by omega
              have h3 : ¬ (i = j + 1) := by omega
              have h4 : ¬ (i > j + 1) := by omega
              have h5 : ¬ (i - 1 = j) := by omega
              have h6 : ¬ (i - 1 > j) := by omega
              simp [heq, h2, h3, h4, h5, h6, hsubstNeut, HRes.mapNSubst, nsubstNeut]
            · by_cases heqj : i = j + 1
              · subst heqj
                have h1 : ¬ (j + 1 = k) := by omega
                have h2 : j + 1 > k := by omega
                simp only [h1, h2, ite_false, ite_true, Nat.add_sub_cancel, HRes.mapNSubst,
                  nsubstNeut]
                rw [hsubstNeut_shiftAt]
              · have h2 : i > k := by omega
                have h4 : i > j + 1 := by omega
                have h5 : ¬ (i - 1 = j) := by omega
                have h6 : i - 1 > j := by omega
                have h7 : ¬ (i - 1 = k) := by omega
                have h8 : i - 1 > k := by omega
                simp [heq, h2, heqj, h4, h5, h6, h7, h8, hsubstNeut, HRes.mapNSubst, nsubstNeut]
    | .const _ => by rw [nsubstNeut, hsubstNeut, hsubstNeut]; rfl
    | .mvar _ σ => by
        rw [nsubstNeut, hsubstNeut, hsubstNeut]
        simp only [HRes.mapNSubst, nsubstNeut]
        rw [nsubst_hsubstSubst_step n α hle ih hkj r₀ m₀ σ]
    | .app r₁ arg => by
        rw [nsubstNeut, hsubstNeut, hsubstNeut]
        rw [← nsubst_hsubstNorm_step n α hle ih hkj r₀ m₀ arg,
          ← nsubst_hsubstNeut_step n α hle ih hkj r₀ m₀ r₁]
        cases hsubstNeut α k m₀ r₁ with
        | neut _ => rfl
        | norm m' β hβ =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [HRes.mapNSubst, nsubstNorm]
              have hα₁ : α₁.size ≤ n := by simp [SimpleTy.size] at hβ; omega
              have hstep := ih α₁ hα₁ (Nat.zero_le j) r₀ (hsubstNorm α k m₀ arg) body
              simpa [shiftAt_zero] using hstep

  private theorem nsubst_hsubstNorm_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {j k : Nat}, k ≤ j → ∀ r₀ m₀ m,
          nsubstNorm j r₀ (hsubstNorm α₁ k m₀ m) =
            hsubstNorm α₁ k (nsubstNorm j r₀ m₀) (nsubstNorm (j + 1) (renLFNeut (shiftAt k) r₀) m))
      {j k : Nat} (hkj : k ≤ j) (r₀ : Neutral) (m₀ : Normal) :
      ∀ m : Normal,
        nsubstNorm j r₀ (hsubstNorm α k m₀ m) =
          hsubstNorm α k (nsubstNorm j r₀ m₀) (nsubstNorm (j + 1) (renLFNeut (shiftAt k) r₀) m)
    | .neut r => by
        rw [nsubstNorm, hsubstNorm, hsubstNorm,
          ← nsubst_hsubstNeut_step n α hle ih hkj r₀ m₀ r]
        cases hsubstNeut α k m₀ r <;> rfl
    | .lam body => by
        rw [nsubstNorm, hsubstNorm, hsubstNorm, nsubstNorm]
        have hstep := nsubst_hsubstNorm_step n α hle ih (Nat.succ_le_succ hkj)
          (renLFNeut Nat.succ r₀) (renLFNorm Nat.succ m₀) body
        have hm : nsubstNorm (j + 1) (renLFNeut Nat.succ r₀) (renLFNorm Nat.succ m₀) =
            renLFNorm Nat.succ (nsubstNorm j r₀ m₀) :=
          (renLFNorm_nsubstNorm_compat (RenCompat.succ j) r₀ m₀).symm
        have hr : renLFNeut (shiftAt (k + 1)) (renLFNeut Nat.succ r₀) =
            renLFNeut Nat.succ (renLFNeut (shiftAt k) r₀) := by
          rw [renLFNeut_comp, renLFNeut_comp]
          congr 1
          funext i
          simp only [Function.comp_apply, shiftAt]
          by_cases h : i < k
          · simp [h]
          · have h' : ¬ (i + 1 < k + 1) := by omega
            simp [h, h']
        simpa [hm, hr] using hstep

  private theorem nsubst_hsubstSubst_step (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {j k : Nat}, k ≤ j → ∀ r₀ m₀ m,
          nsubstNorm j r₀ (hsubstNorm α₁ k m₀ m) =
            hsubstNorm α₁ k (nsubstNorm j r₀ m₀) (nsubstNorm (j + 1) (renLFNeut (shiftAt k) r₀) m))
      {j k : Nat} (hkj : k ≤ j) (r₀ : Neutral) (m₀ : Normal) :
      ∀ σ : LFSubst,
        nsubstSubst j r₀ (hsubstSubst α k m₀ σ) =
          hsubstSubst α k (nsubstNorm j r₀ m₀)
            (nsubstSubst (j + 1) (renLFNeut (shiftAt k) r₀) σ)
    | .empty => by rw [nsubstSubst, hsubstSubst, hsubstSubst]; rfl
    | .wk _ => by rw [nsubstSubst, hsubstSubst, hsubstSubst]; rfl
    | .snoc σ₁ m => by
        rw [nsubstSubst, hsubstSubst, hsubstSubst, nsubstSubst,
          nsubst_hsubstSubst_step n α hle ih hkj r₀ m₀ σ₁,
          nsubst_hsubstNorm_step n α hle ih hkj r₀ m₀ m]
end

end NSubstStep

private theorem nsubst_hsubstNorm_aux :
    ∀ (n : Nat) (α : SimpleTy), α.size ≤ n →
      ∀ {j k : Nat}, k ≤ j → ∀ r₀ m₀ m,
        nsubstNorm j r₀ (hsubstNorm α k m₀ m) =
          hsubstNorm α k (nsubstNorm j r₀ m₀) (nsubstNorm (j + 1) (renLFNeut (shiftAt k) r₀) m)
  | 0, α, hle => by cases α <;> simp [SimpleTy.size] at hle
  | n + 1, α, hle => nsubst_hsubstNorm_step n α hle (nsubst_hsubstNorm_aux n)

/-- Neutral substitution commutes with hereditary substitution on normal terms (`k ≤ j`). -/
theorem nsubstNorm_hsubstNorm {j k : Nat} (hkj : k ≤ j) (α : SimpleTy) (r₀ : Neutral)
    (m₀ m : Normal) :
    nsubstNorm j r₀ (hsubstNorm α k m₀ m) =
      hsubstNorm α k (nsubstNorm j r₀ m₀) (nsubstNorm (j + 1) (renLFNeut (shiftAt k) r₀) m) :=
  nsubst_hsubstNorm_aux α.size α (Nat.le_refl _) hkj r₀ m₀ m

/-- Neutral substitution commutes with hereditary substitution on atomic types (`k ≤ j`). -/
theorem nsubstAtom_hsubstAtom {j k : Nat} (hkj : k ≤ j) (α : SimpleTy) (r₀ : Neutral)
    (m₀ : Normal) (P : Atom) :
    nsubstAtom j r₀ (hsubstAtom α k m₀ P) =
      hsubstAtom α k (nsubstNorm j r₀ m₀) (nsubstAtom (j + 1) (renLFNeut (shiftAt k) r₀) P) := by
  cases P with
  | mk h args =>
    simp only [nsubstAtom_mk, hsubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact nsubstNorm_hsubstNorm hkj α r₀ m₀ m

/-- Neutral substitution commutes with hereditary substitution on LF types (`k ≤ j`). -/
theorem nsubstType_hsubstType {j k : Nat} (hkj : k ≤ j) (α : SimpleTy) (r₀ : Neutral)
    (m₀ : Normal) :
    ∀ A : LFType,
      nsubstType j r₀ (hsubstType α k m₀ A) =
        hsubstType α k (nsubstNorm j r₀ m₀) (nsubstType (j + 1) (renLFNeut (shiftAt k) r₀) A)
  | .atom P => by simp [hsubstType, nsubstType, nsubstAtom_hsubstAtom hkj]
  | .imp a b => by
      simp [hsubstType, nsubstType, nsubstType_hsubstType hkj α r₀ m₀ a,
        nsubstType_hsubstType hkj α r₀ m₀ b]
  | .pi a b => by
      simp only [hsubstType, nsubstType, nsubstType_hsubstType hkj α r₀ m₀ a]
      have hstep := nsubstType_hsubstType (Nat.succ_le_succ hkj) α (renLFNeut Nat.succ r₀)
        (renLFNorm Nat.succ m₀) b
      have hm : nsubstNorm (j + 1) (renLFNeut Nat.succ r₀) (renLFNorm Nat.succ m₀) =
          renLFNorm Nat.succ (nsubstNorm j r₀ m₀) :=
        (renLFNorm_nsubstNorm_compat (RenCompat.succ j) r₀ m₀).symm
      have hr : renLFNeut (shiftAt (k + 1)) (renLFNeut Nat.succ r₀) =
          renLFNeut Nat.succ (renLFNeut (shiftAt k) r₀) := by
        rw [renLFNeut_comp, renLFNeut_comp]
        congr 1
        funext i
        simp only [Function.comp_apply]
        by_cases h : i < k
        · rw [shiftAt_of_lt h, shiftAt_of_lt (Nat.succ_lt_succ h)]
        · have hge : k ≤ i := Nat.le_of_not_lt h
          rw [shiftAt_of_ge hge, shiftAt_of_ge (Nat.succ_le_succ hge)]
      simpa [hm, hr] using hstep

/-! ## Canonicality Preservation and η-Identity for Hereditary Substitution -/

/-- Canonicality predicate for `HRes`. -/
@[expose] def CanonHRes (sig : Signature) (Δ : MetaCtx) (b : LFBase) (Γs : List SimpleTy)
    {α : SimpleTy} (res : HRes α) (β : SimpleTy) : Prop :=
  match res with
  | .neut r => CanonNeut sig Δ b Γs r β
  | .norm m γ _ => γ = β ∧ CanonNorm sig Δ b Γs m β

section CanonHSubstStep

mutual
  private theorem canon_hsubstNeut_step (sig : Signature) (Δ : MetaCtx) (b : LFBase)
      (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {Γs k m₀ m β}, k ≤ Γs.length → CanonNorm sig Δ b Γs m₀ α₁ →
          CanonNorm sig Δ b (insertAt k α₁ Γs) m β →
          CanonNorm sig Δ b Γs (hsubstNorm α₁ k m₀ m) β)
      {Γs : List SimpleTy} {k : Nat} {m₀ : Normal} {r : Neutral} {β : SimpleTy}
      (hk : k ≤ Γs.length) (hm₀ : CanonNorm sig Δ b Γs m₀ α) :
      CanonNeut sig Δ b (insertAt k α Γs) r β → CanonHRes sig Δ b Γs (hsubstNeut α k m₀ r) β
    | .var hi => by
        rw [hsubstNeut]
        rename_i i
        by_cases heq : i = k
        · subst heq
          simp only [ite_true]
          rw [insertAt_getElem?_eq hk] at hi
          injection hi with hα; subst hα
          exact ⟨rfl, hm₀⟩
        · by_cases hgt : i > k
          · simp only [heq, hgt, ite_false, ite_true]
            rw [insertAt_getElem?_gt hgt hk] at hi
            exact .var hi
          · simp only [heq, hgt, ite_false]
            rw [insertAt_getElem?_lt (by omega) hk] at hi
            exact .var hi
    | .const hc => by rw [hsubstNeut]; exact .const hc
    | .mvar hu hσ => by
        rw [hsubstNeut]
        exact .mvar hu (canon_hsubstSubst_step sig Δ b n α hle ih hk hm₀ hσ)
    | .app hr₁ harg => by
        rename_i r₁ arg α₁
        rw [hsubstNeut]
        have h1 := canon_hsubstNeut_step sig Δ b n α hle ih hk hm₀ hr₁
        have h2 := canon_hsubstNorm_step sig Δ b n α hle ih hk hm₀ harg
        cases hres : hsubstNeut α k m₀ r₁ with
        | neut r₁' =>
          rw [hres] at h1
          exact .app h1 h2
        | norm m' γ hγ =>
          rw [hres] at h1
          rcases h1 with ⟨rfl, hm'⟩
          cases hm' with
          | lam hbody =>
            have hα₁ : α₁.size ≤ n := by simp [SimpleTy.size] at hγ; omega
            exact ⟨rfl, ih α₁ hα₁ (Nat.zero_le _) h2 hbody⟩

  private theorem canon_hsubstNorm_step (sig : Signature) (Δ : MetaCtx) (b : LFBase)
      (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {Γs k m₀ m β}, k ≤ Γs.length → CanonNorm sig Δ b Γs m₀ α₁ →
          CanonNorm sig Δ b (insertAt k α₁ Γs) m β →
          CanonNorm sig Δ b Γs (hsubstNorm α₁ k m₀ m) β)
      {Γs : List SimpleTy} {k : Nat} {m₀ m : Normal} {β : SimpleTy}
      (hk : k ≤ Γs.length) (hm₀ : CanonNorm sig Δ b Γs m₀ α) :
      CanonNorm sig Δ b (insertAt k α Γs) m β → CanonNorm sig Δ b Γs (hsubstNorm α k m₀ m) β
    | .neut hr => by
        rw [hsubstNorm]
        have h1 := canon_hsubstNeut_step sig Δ b n α hle ih hk hm₀ hr
        cases hres : hsubstNeut α k m₀ _ with
        | neut _ => rw [hres] at h1; exact .neut h1
        | norm _ _ _ =>
          rw [hres] at h1
          rcases h1 with ⟨rfl, hm'⟩
          exact hm'
    | .lam hbody => by
        rw [hsubstNorm]
        exact .lam (canon_hsubstNorm_step sig Δ b n α hle ih (k := k + 1) (by simp; omega)
          (hm₀.renLF (fun _ h ↦ h) (fun _ _ h ↦ h)) hbody)

  private theorem canon_hsubstSubst_step (sig : Signature) (Δ : MetaCtx) (b : LFBase)
      (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ih : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {Γs k m₀ m β}, k ≤ Γs.length → CanonNorm sig Δ b Γs m₀ α₁ →
          CanonNorm sig Δ b (insertAt k α₁ Γs) m β →
          CanonNorm sig Δ b Γs (hsubstNorm α₁ k m₀ m) β)
      {Γs : List SimpleTy} {k : Nat} {m₀ : Normal} {σ : LFSubst} {Φb : LFBase}
      {skels : List SimpleTy}
      (hk : k ≤ Γs.length) (hm₀ : CanonNorm sig Δ b Γs m₀ α) :
      CanonSubst sig Δ b (insertAt k α Γs) σ Φb skels →
      CanonSubst sig Δ b Γs (hsubstSubst α k m₀ σ) Φb skels
    | .empty => by rw [hsubstSubst]; exact .empty
    | .wk h hG => by rw [hsubstSubst]; exact .wk h hG
    | .snoc hσ₁ hm => by
        rw [hsubstSubst]
        exact .snoc (canon_hsubstSubst_step sig Δ b n α hle ih hk hm₀ hσ₁)
          (canon_hsubstNorm_step sig Δ b n α hle ih hk hm₀ hm)
end

end CanonHSubstStep

private theorem canon_hsubstNorm_aux (sig : Signature) (Δ : MetaCtx) (b : LFBase) :
    ∀ (n : Nat) (α : SimpleTy), α.size ≤ n →
      ∀ {Γs k m₀ m β}, k ≤ Γs.length → CanonNorm sig Δ b Γs m₀ α →
        CanonNorm sig Δ b (insertAt k α Γs) m β →
        CanonNorm sig Δ b Γs (hsubstNorm α k m₀ m) β
  | 0, α, hle => by cases α <;> simp [SimpleTy.size] at hle
  | n + 1, α, hle => canon_hsubstNorm_step sig Δ b n α hle (canon_hsubstNorm_aux sig Δ b n)

/-- Hereditary substitution preserves normal canonicality. -/
theorem CanonNorm.hsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy}
    {k : Nat} {m₀ m : Normal} {α β : SimpleTy}
    (hk : k ≤ Γs.length) (hm₀ : CanonNorm sig Δ b Γs m₀ α)
    (hm : CanonNorm sig Δ b (insertAt k α Γs) m β) :
    CanonNorm sig Δ b Γs (hsubstNorm α k m₀ m) β :=
  canon_hsubstNorm_aux sig Δ b α.size α (Nat.le_refl _) hk hm₀ hm

/-- Hereditary substitution preserves atomic type canonicality. -/
theorem CanonAtom.hsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy}
    {k : Nat} {m₀ : Normal} {α : SimpleTy} {P : Atom}
    (hk : k ≤ Γs.length) (hm₀ : CanonNorm sig Δ b Γs m₀ α)
    (hP : CanonAtom sig Δ b (insertAt k α Γs) P) :
    CanonAtom sig Δ b Γs (hsubstAtom α k m₀ P) := by
  rw [canonAtom_iff] at hP ⊢
  simp only [hsubstAtom]
  suffices ∀ {ms : List Normal} {sks : List SimpleTy},
      CanonArgs sig Δ b (insertAt k α Γs) ms sks →
      CanonArgs sig Δ b Γs (ms.map (hsubstNorm α k m₀)) sks from this hP
  intro ms sks h
  induction ms generalizing sks with
  | nil => cases sks <;> exact h
  | cons m ms ih =>
    cases sks with
    | nil => exact h
    | cons β sks => exact ⟨CanonNorm.hsubst hk hm₀ h.1, ih h.2⟩

/-- Hereditary substitution preserves LF type canonicality. -/
theorem CanonType.hsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase} :
    ∀ {A : LFType} {Γs : List SimpleTy} {k : Nat} {m₀ : Normal} {α : SimpleTy},
      k ≤ Γs.length → CanonNorm sig Δ b Γs m₀ α →
      CanonType sig Δ b (insertAt k α Γs) A →
      CanonType sig Δ b Γs (hsubstType α k m₀ A)
  | .atom _, _, _, _, _, hk, hm₀, h => CanonAtom.hsubst hk hm₀ h
  | .imp _ _, _, _, _, _, hk, hm₀, ⟨ha, hc⟩ => ⟨ha.hsubst hk hm₀, hc.hsubst hk hm₀⟩
  | .pi a c, Γs, k, m₀, α, hk, hm₀, ⟨ha, hc⟩ => by
      refine ⟨ha.hsubst hk hm₀, ?_⟩
      have hm₀' : CanonNorm sig Δ b (a.erase :: Γs) (renLFNorm Nat.succ m₀) α :=
        hm₀.renLF (fun _ h ↦ h) (fun _ _ h ↦ h)
      have hstep := hc.hsubst (k := k + 1) (Γs := a.erase :: Γs) (by simp; omega) hm₀'
      simpa [hsubstType_erase] using hstep

/-- If hereditary substitution reduces neutral `s` to neutral `s'`, it commutes with `etaExpand`. -/
theorem hsubstNorm_etaExpand_of_neut (α : SimpleTy) :
    ∀ (δ : SimpleTy) {k : Nat} {m₀ : Normal} {s s' : Neutral},
      hsubstNeut α k m₀ s = .neut s' →
      hsubstNorm α k m₀ (etaExpand δ s) = etaExpand δ s'
  | .base, _, _, _, _, hs => by
      simp [etaExpand, hsubstNorm, hs, HRes.toNorm]
  | .arr δ₁ δ₂, k, m₀, s, s', hs => by
      simp only [etaExpand, hsubstNorm]
      congr 1
      apply hsubstNorm_etaExpand_of_neut α δ₂
      rw [hsubstNeut]
      have hs' : hsubstNeut α (k + 1) (renLFNorm Nat.succ m₀) (renLFNeut Nat.succ s) =
          .neut (renLFNeut Nat.succ s') := by
        have hc := renLFNeut_hsubstNeut_compat (RenCompat.succ k) α m₀ s
        rw [hs] at hc
        simpa [HRes.mapRenLF] using hc.symm
      rw [hs']
      have heta : hsubstNorm α (k + 1) (renLFNorm Nat.succ m₀) (etaExpand δ₁ (.var 0)) =
          etaExpand δ₁ (.var 0) := by
        have hfix : renLFNorm (shiftAt (k + 1)) (etaExpand δ₁ (.var 0)) =
            etaExpand δ₁ (.var 0) := by
          rw [renLFNorm_etaExpand]
          rfl
        have hsh := hsubstNorm_shiftAt α (k + 1) (renLFNorm Nat.succ m₀) (etaExpand δ₁ (.var 0))
        rwa [hfix] at hsh
      rw [heta]

section EtaIdStep

mutual
  private theorem hsubstNeut_dupAt_step (sig : Signature) (Δ : MetaCtx) (b : LFBase)
      (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ihSelf : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {Γs m}, CanonNorm sig Δ b Γs m α₁ → hsubstNorm α₁ 0 m (etaExpand α₁ (.var 0)) = m)
      {Γs : List SimpleTy} {k : Nat} {r : Neutral} {β : SimpleTy}
      (hk : Γs[k]? = some α) :
      CanonNeut sig Δ b Γs r β →
        (hsubstNeut α k (etaExpand α (.var k)) (renLFNeut (dupAt k) r) = .neut r) ∨
        (∃ hle', hsubstNeut α k (etaExpand α (.var k)) (renLFNeut (dupAt k) r) =
          .norm (etaExpand β r) β hle')
    | .var hi => by
        rename_i i
        rw [renLFNeut, hsubstNeut]
        simp only [dupAt]
        by_cases hlt : i < k
        · have hne : ¬ (i = k) := by omega
          have hng : ¬ (i > k) := by omega
          simp only [hlt, ite_true, hne, hng, ite_false]
          exact .inl trivial
        · by_cases heq : i = k
          · subst heq
            simp only [hlt, ite_false, ite_true]
            rw [hk] at hi
            injection hi with hα; subst hα
            exact .inr ⟨Nat.le_refl _, rfl⟩
          · have hne' : ¬ (i + 1 = k) := by omega
            have hgt' : i + 1 > k := by omega
            simp only [hlt, heq, hne', hgt', ite_false, ite_true, Nat.add_sub_cancel]
            exact .inl trivial
    | .const _ => by rw [renLFNeut, hsubstNeut]; exact .inl rfl
    | .mvar _ hσ => by
        rw [renLFNeut, hsubstNeut, hsubstSubst_dupAt_step sig Δ b n α hle ihSelf hk hσ]
        exact .inl rfl
    | .app hr₁ harg => by
        rename_i r₁ arg γ₁
        rw [renLFNeut, hsubstNeut, hsubstNorm_dupAt_step sig Δ b n α hle ihSelf hk harg]
        rcases hsubstNeut_dupAt_step sig Δ b n α hle ihSelf hk hr₁ with h1 | ⟨hle', h1⟩
        · rw [h1]; exact .inl rfl
        · rw [h1]
          simp only [etaExpand]
          have hγ₁ : γ₁.size ≤ n := by simp [SimpleTy.size] at hle'; omega
          have hstep :
              hsubstNorm γ₁ 0 arg
                (etaExpand β (.app (renLFNeut Nat.succ r₁) (etaExpand γ₁ (.var 0)))) =
              etaExpand β (.app r₁ arg) := by
            apply hsubstNorm_etaExpand_of_neut γ₁ β
            rw [hsubstNeut]
            have hr₁' : hsubstNeut γ₁ 0 arg (renLFNeut Nat.succ r₁) = .neut r₁ := by
              simpa [shiftAt_zero] using hsubstNeut_shiftAt γ₁ 0 arg r₁
            rw [hr₁', ihSelf γ₁ hγ₁ harg]
          refine .inr ⟨by simp [SimpleTy.size] at hle'; omega, ?_⟩
          rw [hstep]

  private theorem hsubstNorm_dupAt_step (sig : Signature) (Δ : MetaCtx) (b : LFBase)
      (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ihSelf : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {Γs m}, CanonNorm sig Δ b Γs m α₁ → hsubstNorm α₁ 0 m (etaExpand α₁ (.var 0)) = m)
      {Γs : List SimpleTy} {k : Nat} {m : Normal} {β : SimpleTy}
      (hk : Γs[k]? = some α) :
      CanonNorm sig Δ b Γs m β →
        hsubstNorm α k (etaExpand α (.var k)) (renLFNorm (dupAt k) m) = m
    | .neut hr => by
        rw [renLFNorm, hsubstNorm]
        rcases hsubstNeut_dupAt_step sig Δ b n α hle ihSelf hk hr with h | ⟨_, h⟩ <;>
          simp [h, HRes.toNorm, etaExpand]
    | .lam hbody => by
        rw [renLFNorm, hsubstNorm, liftRen_dupAt]
        have hstep := hsubstNorm_dupAt_step sig Δ b n α hle ihSelf (k := k + 1) hk hbody
        simpa [renLFNorm_etaExpand, renLFNeut] using hstep

  private theorem hsubstSubst_dupAt_step (sig : Signature) (Δ : MetaCtx) (b : LFBase)
      (n : Nat) (α : SimpleTy) (hle : α.size ≤ n + 1)
      (ihSelf : ∀ α₁ : SimpleTy, α₁.size ≤ n →
        ∀ {Γs m}, CanonNorm sig Δ b Γs m α₁ → hsubstNorm α₁ 0 m (etaExpand α₁ (.var 0)) = m)
      {Γs : List SimpleTy} {k : Nat} {σ : LFSubst} {Φb : LFBase} {skels : List SimpleTy}
      (hk : Γs[k]? = some α) :
      CanonSubst sig Δ b Γs σ Φb skels →
        hsubstSubst α k (etaExpand α (.var k)) (renLFSubst (dupAt k) σ) = σ
    | .empty => by rw [renLFSubst, hsubstSubst]
    | .wk _ _ => by rw [renLFSubst, hsubstSubst]
    | .snoc hσ₁ hm => by
        rw [renLFSubst, hsubstSubst,
          hsubstSubst_dupAt_step sig Δ b n α hle ihSelf hk hσ₁,
          hsubstNorm_dupAt_step sig Δ b n α hle ihSelf hk hm]
end

end EtaIdStep

private theorem hsubst_eta_id_aux (sig : Signature) (Δ : MetaCtx) (b : LFBase) :
    ∀ (n : Nat) (α : SimpleTy), α.size ≤ n →
      (∀ {Γs m}, CanonNorm sig Δ b Γs m α → hsubstNorm α 0 m (etaExpand α (.var 0)) = m) ∧
      (∀ {Γs k m β}, Γs[k]? = some α → CanonNorm sig Δ b Γs m β →
        hsubstNorm α k (etaExpand α (.var k)) (renLFNorm (dupAt k) m) = m) := by
  intro n
  induction n with
  | zero =>
    intro α hle
    cases α <;> simp at hle
  | succ n ih =>
    intro α hle
    have hself : ∀ {Γs : List SimpleTy} {m : Normal},
        CanonNorm sig Δ b Γs m α → hsubstNorm α 0 m (etaExpand α (.var 0)) = m := by
      cases α with
      | base =>
        intro Γs m hm
        cases hm with
        | neut _ => simp [etaExpand, hsubstNorm, hsubstNeut, HRes.toNorm]
      | arr α₁ α₂ =>
        intro Γs m hm
        cases hm with
        | lam hbody =>
          rename_i body
          simp only [etaExpand, hsubstNorm]
          congr 1
          have hα₁ : α₁.size ≤ n := by simp at hle; omega
          have hgen :
              ∀ (γ : SimpleTy) {Γs' : List SimpleTy} {k : Nat} {m_sub m_arg : Normal} {s : Neutral}
                (hleγ : γ.size ≤ α₂.size),
                CanonNorm sig Δ b Γs' m_arg γ →
                hsubstNeut (.arr α₁ α₂) k m_sub s =
                  .norm m_arg γ (by simp; omega) →
                hsubstNorm (.arr α₁ α₂) k m_sub (etaExpand γ s) = m_arg := by
            intro γ
            induction γ with
            | base =>
              intro Γs' k m_sub m_arg s _ _ hs
              simp [etaExpand, hsubstNorm, hs, HRes.toNorm]
            | arr γ₁ γ₂ _ ih₂ =>
              intro Γs' k m_sub m_arg s hleγ hm_arg hs
              cases hm_arg with
              | lam hbody2 =>
                rename_i body2
                simp only [etaExpand, hsubstNorm]
                congr 1
                apply ih₂ (Γs' := γ₁ :: Γs') (k := k + 1) (m_sub := renLFNorm Nat.succ m_sub)
                  (m_arg := body2) (hleγ := by simp at hleγ; omega) hbody2
                rw [hsubstNeut]
                have hs' :
                    hsubstNeut (.arr α₁ α₂) (k + 1) (renLFNorm Nat.succ m_sub)
                      (renLFNeut Nat.succ s) =
                    .norm (renLFNorm Nat.succ (.lam body2)) (.arr γ₁ γ₂)
                      (by simp at hleγ ⊢; omega) := by
                  have hc := renLFNeut_hsubstNeut_compat (RenCompat.succ k) (.arr α₁ α₂) m_sub s
                  rw [hs] at hc
                  simpa [HRes.mapRenLF] using hc.symm
                rw [hs']
                have heta :
                    hsubstNorm (.arr α₁ α₂) (k + 1) (renLFNorm Nat.succ m_sub)
                      (etaExpand γ₁ (.var 0)) = etaExpand γ₁ (.var 0) := by
                  have hfix : renLFNorm (shiftAt (k + 1)) (etaExpand γ₁ (.var 0)) =
                      etaExpand γ₁ (.var 0) := by
                    rw [renLFNorm_etaExpand]
                    rfl
                  have hsh := hsubstNorm_shiftAt (.arr α₁ α₂) (k + 1) (renLFNorm Nat.succ m_sub)
                    (etaExpand γ₁ (.var 0))
                  rwa [hfix] at hsh
                rw [heta]
                simp only [renLFNorm]
                have hdup := (ih γ₁ (by simp at hle hleγ; omega)).2
                  (Γs := γ₁ :: Γs') (k := 0) rfl hbody2
                simpa [dupAt_zero] using hdup
          have hbody_eq :
              hsubstNorm α₁ 0 (etaExpand α₁ (.var 0)) (renLFNorm (liftRen Nat.succ) body) =
                body := by
            have hdup := (ih α₁ hα₁).2 (Γs := α₁ :: Γs) (k := 0) rfl hbody
            simpa [dupAt_zero] using hdup
          apply hgen α₂ (Γs' := α₁ :: Γs) (k := 1)
            (m_sub := renLFNorm Nat.succ (.lam body)) (m_arg := body) (Nat.le_refl _) hbody
          simp only [renLFNeut]
          rw [hsubstNeut, hsubstNeut]
          simp only [ite_true]
          have heta0 :
              hsubstNorm (.arr α₁ α₂) 1 (renLFNorm Nat.succ (.lam body))
                (etaExpand α₁ (.var 0)) = etaExpand α₁ (.var 0) := by
            have hfix : renLFNorm (shiftAt 1) (etaExpand α₁ (.var 0)) =
                etaExpand α₁ (.var 0) := by
              rw [renLFNorm_etaExpand]
              rfl
            have hsh := hsubstNorm_shiftAt (.arr α₁ α₂) 1 (renLFNorm Nat.succ (.lam body))
              (etaExpand α₁ (.var 0))
            rwa [hfix] at hsh
          rw [heta0]
          simp only [renLFNorm]
          rw [hbody_eq]
    exact ⟨hself,
      fun hk hm ↦ hsubstNorm_dupAt_step sig Δ b n α hle (fun α₁ h₁ ↦ (ih α₁ h₁).1) hk hm⟩

/-- Substituting canonical `m` for `0` into `etaExpand α (.var 0)` returns `m`. -/
theorem hsubstNorm_of_etaExpand {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {m : Normal} {α : SimpleTy} (hm : CanonNorm sig Δ b Γs m α) :
    hsubstNorm α 0 m (etaExpand α (.var 0)) = m :=
  (hsubst_eta_id_aux sig Δ b α.size α (Nat.le_refl _)).1 hm

/-- Substituting `etaExpand α (.var k)` into a `dupAt k`-renamed canonical normal term returns
the original term. -/
theorem hsubstNorm_etaExpand_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {k : Nat} {m : Normal} {α β : SimpleTy}
    (hk : Γs[k]? = some α) (hm : CanonNorm sig Δ b Γs m β) :
    hsubstNorm α k (etaExpand α (.var k)) (renLFNorm (dupAt k) m) = m :=
  (hsubst_eta_id_aux sig Δ b α.size α (Nat.le_refl _)).2 hk hm

/-- Substituting `etaExpand α (.var k)` into a `dupAt k`-renamed canonical atomic type returns
the original atomic type. -/
theorem hsubstAtom_etaExpand_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {k : Nat} {P : Atom} {α : SimpleTy}
    (hk : Γs[k]? = some α) (hP : CanonAtom sig Δ b Γs P) :
    hsubstAtom α k (etaExpand α (.var k)) (renLFAtom (dupAt k) P) = P := by
  cases P with
  | mk h args =>
    rw [canonAtom_iff] at hP
    simp only [hsubstAtom, renLFAtom_mk, List.map_map]
    congr 1
    suffices ∀ {ms : List Normal} {sks : List SimpleTy},
        CanonArgs sig Δ b Γs ms sks →
        ms.map (hsubstNorm α k (etaExpand α (.var k)) ∘ renLFNorm (dupAt k)) = ms from this hP
    intro ms sks h
    induction ms generalizing sks with
    | nil => rfl
    | cons m ms ih =>
      cases sks with
      | nil => exact False.elim h
      | cons β sks =>
        simp only [List.map_cons, Function.comp_apply, hsubstNorm_etaExpand_dupAt hk h.1, ih h.2]

/-- Substituting `etaExpand α (.var k)` into a `dupAt k`-renamed canonical LF type returns
the original LF type. -/
theorem hsubstType_etaExpand_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase} :
    ∀ {A : LFType} {Γs : List SimpleTy} {k : Nat} {α : SimpleTy},
      Γs[k]? = some α → CanonType sig Δ b Γs A →
      hsubstType α k (etaExpand α (.var k)) (renLFType (dupAt k) A) = A
  | .atom _, _, _, _, hk, h => by simp [renLFType, hsubstType, hsubstAtom_etaExpand_dupAt hk h]
  | .imp _ _, _, _, _, hk, ⟨ha, hc⟩ => by
      simp [renLFType, hsubstType, hsubstType_etaExpand_dupAt hk ha,
        hsubstType_etaExpand_dupAt hk hc]
  | .pi _ _, _, _, _, hk, ⟨ha, hc⟩ => by
      simp only [renLFType, hsubstType, hsubstType_etaExpand_dupAt hk ha, liftRen_dupAt]
      have hstep := hsubstType_etaExpand_dupAt (k := _ + 1) hk hc
      simpa [renLFNorm_etaExpand, renLFNeut] using hstep

/-- Canonical η-identity at index `0` for `Π x̂:A. B` (`[η(x̂) / 0] (liftRen succ B) = B`). -/
theorem hsubstType_etaExpand_zero {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {α : SimpleTy} {B : LFType}
    (hB : CanonType sig Δ b (α :: Γs) B) :
    hsubstType α 0 (etaExpand α (.var 0)) (renLFType (liftRen Nat.succ) B) = B := by
  simpa [dupAt_zero] using hsubstType_etaExpand_dupAt (k := 0) (Γs := α :: Γs) rfl hB

/-! ## Public Semantic API Lemmas -/

/-- `HRes.toNorm` on `.neut`. -/
@[simp] theorem HRes.toNorm_neut {α : SimpleTy} (r : Neutral) :
    (HRes.neut (α := α) r).toNorm = .neut r := rfl

/-- `HRes.toNorm` on `.norm`. -/
@[simp] theorem HRes.toNorm_norm {α : SimpleTy} (m : Normal) (β : SimpleTy)
    (hle : β.size ≤ α.size) : (HRes.norm (α := α) m β hle).toNorm = m := rfl

/-- Hereditary substitution on an atomic type `⟨h, args⟩`. -/
@[simp] theorem hsubstAtom_mk (α : SimpleTy) (k : Nat) (m₀ : Normal)
    (h : Nat) (args : List Normal) :
    hsubstAtom α k m₀ ⟨h, args⟩ = ⟨h, args.map (hsubstNorm α k m₀)⟩ := rfl

/-- Hereditary substitution on `.atom`. -/
@[simp] theorem hsubstType_atom (α : SimpleTy) (k : Nat) (m₀ : Normal) (P : Atom) :
    hsubstType α k m₀ (.atom P) = .atom (hsubstAtom α k m₀ P) := rfl

/-- Hereditary substitution on `.imp`. -/
@[simp] theorem hsubstType_imp (α : SimpleTy) (k : Nat) (m₀ : Normal) (A B : LFType) :
    hsubstType α k m₀ (.imp A B) = .imp (hsubstType α k m₀ A) (hsubstType α k m₀ B) := rfl

/-- Hereditary substitution on `.pi`. -/
@[simp] theorem hsubstType_pi (α : SimpleTy) (k : Nat) (m₀ : Normal) (A B : LFType) :
    hsubstType α k m₀ (.pi A B) =
      .pi (hsubstType α k m₀ A) (hsubstType α (k + 1) (renLFNorm Nat.succ m₀) B) := rfl

end Papers.arxiv_2311_10439
