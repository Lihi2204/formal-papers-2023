module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjeza Krakulli, Elton Pasku, "Fuzzy
   semigroups via semigroups", arXiv:2310.06728 (v1), https://arxiv.org/abs/2310.06728v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_06728/README.md.
-/

public import Papers.arxiv_2310_06728.Defs
public import PaperLib.GroupTheory.Semigroup.QuasiIdeal

/-!
# Hypograph Correspondences Between Fuzzy and Classical Subsystems

Formalization of Sections 2 and 3 of Anjeza Krakulli and Elton Pasku, *Fuzzy semigroups via
semigroups*, `arXiv:2310.06728v1` (`main.tex`). All results in
this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06728.psi`, `Papers.arxiv_2310_06728.psiInv`,
  `Papers.arxiv_2310_06728.psi_bijective`, `Papers.arxiv_2310_06728.psiEquiv`: the hypograph
  bijection $\Psi : \mathfrak{F}(S) \to F(S \times I)$ between fuzzy subsemigroups of $S$ and
  admissible subsemigroups of $S \times I$.
- `Papers.arxiv_2310_06728.isFuzzySubsemigroup_fiberSup`,
  `Papers.arxiv_2310_06728.psiTilde`, `Papers.arxiv_2310_06728.psiTilde_apply_eq_piecewise`,
  `Papers.arxiv_2310_06728.subset_hypograph_psiTilde`, `Papers.arxiv_2310_06728.psiTilde_psi`,
  `Papers.arxiv_2310_06728.psiTilde_surjective`,
  `Papers.arxiv_2310_06728.not_mem_range_psi_of_const_snd`,
  `Papers.arxiv_2310_06728.not_injective_psiTilde`: the reverse fiber-supremum map
  $\tilde{\Psi} : \mathrm{Sub}(S \times I) \to \mathfrak{F}(S)$ and its surjectivity,
  left-inverse property, and failure of injectivity.
- `Papers.arxiv_2310_06728.psiLeft`, `Papers.arxiv_2310_06728.psiLeftInv`,
  `Papers.arxiv_2310_06728.psiLeft_bijective`, `Papers.arxiv_2310_06728.psiLeftEquiv`,
  `Papers.arxiv_2310_06728.psiRight`, `Papers.arxiv_2310_06728.psiRightInv`,
  `Papers.arxiv_2310_06728.psiRight_bijective`, `Papers.arxiv_2310_06728.psiRightEquiv`:
  restrictions of $\Psi$ giving bijections for fuzzy left ideals and fuzzy right ideals.
- `Papers.arxiv_2310_06728.IsFuzzyQuasiIdeal.le_of_mul_eq_family`,
  `Papers.arxiv_2310_06728.isQuasiIdeal_hypograph`,
  `Papers.arxiv_2310_06728.isFuzzyQuasiIdeal_fuzzyChar_iff`,
  `Papers.arxiv_2310_06728.SatisfiesQuasiIdealConds`,
  `Papers.arxiv_2310_06728.AdmissibleQuasiIdeal`,
  `Papers.arxiv_2310_06728.psiQuasi`, `Papers.arxiv_2310_06728.psiQuasiInv`,
  `Papers.arxiv_2310_06728.psiQuasi_bijective`, `Papers.arxiv_2310_06728.psiQuasiEquiv`:
  the factorization lemma for fuzzy quasi-ideals, hypograph quasi-ideals, characteristic
  fuzzy quasi-ideals, admissible quasi-ideals $Q(S \times I)$, and the bijection
  $\Psi|_{\mathfrak{Q}(S)} : \mathfrak{Q}(S) \to Q(S \times I)$.

## Source correspondence

- `arXiv:2310.06728v1`, Section 2 (`\label{fs=s}`, `main.tex` lines 102–139): `psi`, `psiInv`,
  `psiInv_psi`, `psi_psiInv`, `psi_bijective`, `psiEquiv`.
- `arXiv:2310.06728v1`, Section 2 Remark on $\tilde{\Psi}$ (`main.tex` lines 141–167):
  `isFuzzySubsemigroup_fiberSup`, `psiTilde`, `psiTilde_apply_eq_piecewise`,
  `subset_hypograph_psiTilde`, `psiTilde_psi`, `psiTilde_surjective`,
  `not_mem_range_psi_of_const_snd`, `not_injective_psiTilde`.
- `arXiv:2310.06728v1`, Section 3 (`\label{fl=l}`, `main.tex` lines 174–213): `psiLeft`,
  `psiLeftInv`, `psiLeft_bijective`, `psiLeftEquiv`.
- `arXiv:2310.06728v1`, Section 3 (`\label{fr=r}`, `main.tex` lines 215–218): `psiRight`,
  `psiRightInv`, `psiRight_bijective`, `psiRightEquiv`.
- `arXiv:2310.06728v1`, Section 3 (`\label{lm}`, `main.tex` lines 221–247):
  `IsFuzzyQuasiIdeal.le_of_mul_eq_family`, `isQuasiIdeal_hypograph`.
- `arXiv:2310.06728v1`, Section 3 Proposition on fuzzy quasi-ideals (`main.tex` lines 248–286):
  `SatisfiesQuasiIdealConds`, `AdmissibleQuasiIdeal`, `psiQuasi`, `psiQuasiInv`,
  `psiQuasi_bijective`, `psiQuasiEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06728

private lemma prod_infSemigroup_mul {S : Type*} [Semigroup S] (a b : S)
    (x y : unitInterval) :
    ((a, (⟨x⟩ : Semigroup.InfSemigroup unitInterval)) * (b, ⟨y⟩)) = (a * b, ⟨x ⊓ y⟩) :=
  Prod.ext rfl (Semigroup.InfSemigroup.ext (Semigroup.InfSemigroup.mul_val ⟨x⟩ ⟨y⟩))

/-! ### 1. Bijection Between Fuzzy Subsemigroups and Admissible Subsemigroups -/

section SubsemigroupCorrespondence
variable {S : Type*} [Semigroup S]

/-- The hypograph map $\Psi : \mathfrak{F}(S) \to F(S \times I)$ sending a fuzzy subsemigroup
$f$ to the admissible subsemigroup $\mathfrak{S}(S, f) = \{(b, y) \in S \times I : y \le f(b)\}$.
-/
def psi (f : FuzzySubsemigroup S) : AdmissibleSubsemigroup S :=
  ⟨hypographSubsemigroup f, by
    rw [coe_hypographSubsemigroup]
    exact satisfiesHypographConds_hypograph f⟩

@[simp] theorem psi_toSubsemigroup (f : FuzzySubsemigroup S) :
    (psi f).toSubsemigroup = hypographSubsemigroup f := by rfl

@[simp] theorem coe_psi (f : FuzzySubsemigroup S) :
    (psi f : Set (S × Semigroup.InfSemigroup unitInterval)) = hypograph f := by
  rw [← AdmissibleSubsemigroup.coe_toSubsemigroup, psi_toSubsemigroup, coe_hypographSubsemigroup]

@[simp] theorem mem_psi_iff {f : FuzzySubsemigroup S}
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ psi f ↔ p.2.val ≤ f p.1 := by
  rw [AdmissibleSubsemigroup.mem_iff, psi_toSubsemigroup, mem_hypographSubsemigroup_iff]

/-- The fiber supremum of an admissible subsemigroup $T \in F(S \times I)$ is a fuzzy
subsemigroup of $S$. -/
theorem isFuzzySubsemigroup_fiberSup_of_admissible (T : AdmissibleSubsemigroup S) :
    IsFuzzySubsemigroup
      (fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval))) := by
  rw [isFuzzySubsemigroup_iff]
  intro a b
  have hconds : SatisfiesHypographConds (T : Set (S × Semigroup.InfSemigroup unitInterval)) := by
    rw [← AdmissibleSubsemigroup.coe_toSubsemigroup]
    exact T.conds
  have ha : (a, ⟨fiberSup (T : Set _) a⟩) ∈ T := hconds.fiberSup_mem a
  have hb : (b, ⟨fiberSup (T : Set _) b⟩) ∈ T := hconds.fiberSup_mem b
  have hab : (a * b, ⟨fiberSup (T : Set _) a ⊓ fiberSup (T : Set _) b⟩) ∈
      (T : Set (S × Semigroup.InfSemigroup unitInterval)) := by
    rw [← prod_infSemigroup_mul]
    exact T.mul_mem ha hb
  exact le_fiberSup_of_mem hab

/-- The inverse map $\Psi^{-1} : F(S \times I) \to \mathfrak{F}(S)$ taking an admissible
subsemigroup $T$ to its fiber-supremum fuzzy subsemigroup
$b \mapsto \sup\{y \in [0, 1] : (b, y) \in T\}$. -/
noncomputable def psiInv (T : AdmissibleSubsemigroup S) : FuzzySubsemigroup S :=
  ⟨fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)),
    isFuzzySubsemigroup_iff.mp (isFuzzySubsemigroup_fiberSup_of_admissible T)⟩

theorem coe_psiInv (T : AdmissibleSubsemigroup S) :
    (psiInv T : S → unitInterval) =
      fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)) := by
  exact FuzzySubsemigroup.coe_mk _ _

@[simp] theorem psiInv_apply (T : AdmissibleSubsemigroup S) (b : S) :
    psiInv T b = fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)) b :=
  congrFun (coe_psiInv T) b

theorem psiInv_psi (f : FuzzySubsemigroup S) : psiInv (psi f) = f := by
  ext b
  rw [psiInv_apply, coe_psi, fiberSup_hypograph]

theorem psi_psiInv (T : AdmissibleSubsemigroup S) : psi (psiInv T) = T := by
  ext p
  rw [mem_psi_iff, psiInv_apply, T.mem_iff_le_fiberSup]

theorem psi_injective : Function.Injective (psi (S := S)) :=
  Function.LeftInverse.injective psiInv_psi

theorem psi_surjective : Function.Surjective (psi (S := S)) :=
  Function.RightInverse.surjective psi_psiInv

/-- The hypograph map $\Psi : \mathfrak{F}(S) \to F(S \times I)$ is bijective. -/
theorem psi_bijective : Function.Bijective (psi (S := S)) :=
  ⟨psi_injective, psi_surjective⟩

theorem psi_le_iff {f g : FuzzySubsemigroup S} : psi f ≤ psi g ↔ f ≤ g := by
  refine ⟨fun h b ↦ ?_, fun h p hp ↦ ?_⟩
  · have hb : (b, ⟨f b⟩) ∈ psi g := h (mem_psi_iff.mpr le_rfl)
    exact mem_psi_iff.mp hb
  · exact mem_psi_iff.mpr ((mem_psi_iff.mp hp).trans (h p.1))

end SubsemigroupCorrespondence

/-- The equivalence $\Psi : \mathfrak{F}(S) \simeq F(S \times I)$ between fuzzy subsemigroups of
$S$ and admissible subsemigroups of $S \times I$. -/
noncomputable def psiEquiv (S : Type*) [Semigroup S] :
    FuzzySubsemigroup S ≃ AdmissibleSubsemigroup S where
  toFun := psi
  invFun := psiInv
  left_inv := psiInv_psi
  right_inv := psi_psiInv

@[simp] theorem psiEquiv_apply {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    psiEquiv S f = psi f := by rfl

@[simp] theorem psiEquiv_symm_apply {S : Type*} [Semigroup S] (T : AdmissibleSubsemigroup S) :
    (psiEquiv S).symm T = psiInv T := by rfl

/-! ### 2. The Reverse Correspondence $\tilde{\Psi} : \mathrm{Sub}(S \times I) \to \mathfrak{F}(S)$
-/

section ReverseCorrespondence
variable {S : Type*} [Semigroup S]

/-- The fiber supremum of any subsemigroup $T \le S \times I$ is a fuzzy subsemigroup of $S$. -/
theorem isFuzzySubsemigroup_fiberSup
    (T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)) :
    IsFuzzySubsemigroup
      (fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval))) := by
  rw [isFuzzySubsemigroup_iff]
  intro a b
  by_contra hlt
  push Not at hlt
  have ha : fiberSup (T : Set _) (a * b) < fiberSup (T : Set _) a :=
    hlt.trans_le inf_le_left
  have hb : fiberSup (T : Set _) (a * b) < fiberSup (T : Set _) b :=
    hlt.trans_le inf_le_right
  obtain ⟨x, hx, hax⟩ := lt_fiberSup_iff.mp ha
  obtain ⟨y, hy, hby⟩ := lt_fiberSup_iff.mp hb
  have hxy : (a * b, ⟨x ⊓ y⟩) ∈ (T : Set (S × Semigroup.InfSemigroup unitInterval)) := by
    rw [← prod_infSemigroup_mul]
    exact T.mul_mem hx hy
  exact not_lt_of_ge (le_fiberSup_of_mem hxy) (lt_min hax hby)

/-- The reverse map $\tilde{\Psi} : \mathrm{Sub}(S \times I) \to \mathfrak{F}(S)$ sending every
subsemigroup $T$ of $S \times I$ to its fiber-supremum fuzzy subsemigroup. -/
noncomputable def psiTilde
    (T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)) : FuzzySubsemigroup S :=
  ⟨fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)),
    isFuzzySubsemigroup_iff.mp (isFuzzySubsemigroup_fiberSup T)⟩

theorem coe_psiTilde
    (T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)) :
    (psiTilde T : S → unitInterval) =
      fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)) := by
  exact FuzzySubsemigroup.coe_mk _ _

@[simp] theorem psiTilde_apply
    (T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)) (a : S) :
    psiTilde T a = fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)) a :=
  congrFun (coe_psiTilde T) a

/-- Piecewise description of $\tilde{\Psi}(T)$: it takes the fiber supremum on $\pi_1(T)$ and
$0$ outside $\pi_1(T)$. -/
theorem psiTilde_apply_eq_piecewise
    (T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)) (a : S)
    [Decidable (a ∈ Prod.fst '' (T : Set (S × Semigroup.InfSemigroup unitInterval)))] :
    psiTilde T a =
      if a ∈ Prod.fst '' (T : Set (S × Semigroup.InfSemigroup unitInterval)) then
        fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval)) a
      else 0 := by
  split_ifs with ha
  · exact psiTilde_apply T a
  · rw [psiTilde_apply, fiberSup_eq_zero_of_notMem_fst ha]

/-- Every subsemigroup $T \le S \times I$ is contained in the hypograph of
$\tilde{\Psi}(T)$. -/
theorem subset_hypograph_psiTilde
    (T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)) :
    (T : Set (S × Semigroup.InfSemigroup unitInterval)) ⊆ hypograph (psiTilde T) := by
  rw [coe_psiTilde]
  exact subset_hypograph_fiberSup (T : Set (S × Semigroup.InfSemigroup unitInterval))

/-- $\tilde{\Psi}$ is a left inverse of $\Psi$ viewed into $\mathrm{Sub}(S \times I)$. -/
theorem psiTilde_psi (f : FuzzySubsemigroup S) :
    psiTilde (psi f).toSubsemigroup = f := by
  ext a
  rw [psiTilde_apply, psi_toSubsemigroup, coe_hypographSubsemigroup, fiberSup_hypograph]

/-- The reverse map $\tilde{\Psi} : \mathrm{Sub}(S \times I) \to \mathfrak{F}(S)$ is
surjective. -/
theorem psiTilde_surjective : Function.Surjective (psiTilde (S := S)) :=
  fun f ↦ ⟨(psi f).toSubsemigroup, psiTilde_psi f⟩

/-- No nonempty subsemigroup $T \le S \times I$ whose second projection is constantly a
positive value $t \in (0, 1]$ lies in the image of $\Psi$. -/
theorem not_mem_range_psi_of_const_snd
    {T : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)}
    (hne : (T : Set (S × Semigroup.InfSemigroup unitInterval)).Nonempty)
    (t : PosUnitInterval)
    (ht : ∀ p ∈ T, p.2.val = t.val) :
    ¬ ∃ f : FuzzySubsemigroup S, (psi f).toSubsemigroup = T := by
  rintro ⟨f, hf⟩
  rcases hne with ⟨⟨a, _⟩, _⟩
  have h0 : (a, (⟨0⟩ : Semigroup.InfSemigroup unitInterval)) ∈ (psi f).toSubsemigroup := by
    rw [psi_toSubsemigroup, mem_hypographSubsemigroup_iff]
    exact unitInterval.nonneg'
  rw [hf] at h0
  exact t.val_ne_zero (ht _ h0).symm

/-- Whenever $S$ is nonempty, $\tilde{\Psi} : \mathrm{Sub}(S \times I) \to \mathfrak{F}(S)$ is
not injective. -/
theorem not_injective_psiTilde [Nonempty S] : ¬ Function.Injective (psiTilde (S := S)) := by
  intro hinj
  let T₁ : Subsemigroup (S × Semigroup.InfSemigroup unitInterval) :=
    { carrier := {p | p.2.val = 1}
      mul_mem' := fun {p q} hp hq ↦ by
        have hp' : p.2.val = 1 := hp
        have hq' : q.2.val = 1 := hq
        change (p * q).2.val = 1
        rw [Prod.snd_mul, Semigroup.InfSemigroup.mul_val, hp', hq', inf_idem] }
  have h₁ : psiTilde T₁ = FuzzySubsemigroup.full S := by
    ext a
    rw [psiTilde_apply, FuzzySubsemigroup.full_apply]
    have ha1 : (a, (⟨1⟩ : Semigroup.InfSemigroup unitInterval)) ∈
        (T₁ : Set (S × Semigroup.InfSemigroup unitInterval)) := rfl
    exact le_antisymm unitInterval.le_one' (le_fiberSup_of_mem ha1)
  have h₂ : psiTilde (psi (FuzzySubsemigroup.full S)).toSubsemigroup =
      FuzzySubsemigroup.full S :=
    psiTilde_psi (FuzzySubsemigroup.full S)
  have heq : (psi (FuzzySubsemigroup.full S)).toSubsemigroup = T₁ := hinj (h₂.trans h₁.symm)
  obtain ⟨a⟩ := ‹Nonempty S›
  have hne : (T₁ : Set (S × Semigroup.InfSemigroup unitInterval)).Nonempty :=
    ⟨(a, ⟨1⟩), rfl⟩
  exact not_mem_range_psi_of_const_snd hne PosUnitInterval.one
    (fun _ hp ↦ by rw [PosUnitInterval.val_one]; exact hp)
    ⟨FuzzySubsemigroup.full S, heq⟩

end ReverseCorrespondence

/-! ### 3. Bijections for Fuzzy Left Ideals and Fuzzy Right Ideals -/

section OneSidedIdealCorrespondences
variable {S : Type*} [Semigroup S]

/-- The restriction $\Psi|_{\mathfrak{L}(S)} : \mathfrak{L}(S) \to L(S \times I)$ sending a
fuzzy left ideal $f$ to the admissible left ideal $\mathcal{L}(S, f)$. -/
def psiLeft (f : FuzzyLeftIdeal S) : AdmissibleLeftIdeal S where
  carrier := hypograph f
  isLeftIdeal := isLeftIdealSet_hypograph f.isFuzzyLeftIdeal
  conds := satisfiesHypographConds_hypograph f

@[simp] theorem coe_psiLeft (f : FuzzyLeftIdeal S) :
    (psiLeft f : Set (S × Semigroup.InfSemigroup unitInterval)) = hypograph f := by
  exact AdmissibleLeftIdeal.coe_mk _ _ _

@[simp] theorem mem_psiLeft_iff {f : FuzzyLeftIdeal S}
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ psiLeft f ↔ p.2.val ≤ f p.1 := by
  rw [← SetLike.mem_coe, coe_psiLeft, mem_hypograph_iff]

theorem psiLeft_toAdmissibleSubsemigroup (f : FuzzyLeftIdeal S) :
    (psiLeft f).toAdmissibleSubsemigroup = psi f.toFuzzySubsemigroup := by
  ext p
  rw [AdmissibleLeftIdeal.mem_toAdmissibleSubsemigroup_iff, mem_psiLeft_iff, mem_psi_iff,
    FuzzyLeftIdeal.toFuzzySubsemigroup_apply]

/-- The fiber supremum of an admissible left ideal $L \in L(S \times I)$ is a fuzzy left ideal
of $S$. -/
theorem isFuzzyLeftIdeal_fiberSup_of_admissible (L : AdmissibleLeftIdeal S) :
    IsFuzzyLeftIdeal (fiberSup (L : Set (S × Semigroup.InfSemigroup unitInterval))) := by
  rw [isFuzzyLeftIdeal_iff, AdmissibleLeftIdeal.coe_eq_carrier]
  intro a b
  have hb : (b, ⟨fiberSup L.carrier b⟩) ∈ L.carrier := L.conds.fiberSup_mem b
  have hab : (a * b, ⟨fiberSup L.carrier b⟩) ∈ L.carrier := by
    have hmul := (Semigroup.isLeftIdealSet_iff.mp L.isLeftIdeal) (a, ⟨1⟩)
      (b, ⟨fiberSup L.carrier b⟩) hb
    rw [prod_infSemigroup_mul, inf_eq_right.mpr unitInterval.le_one'] at hmul
    exact hmul
  exact le_fiberSup_of_mem hab

/-- The inverse map $L(S \times I) \to \mathfrak{L}(S)$ sending an admissible left ideal to its
fiber-supremum fuzzy left ideal. -/
noncomputable def psiLeftInv (L : AdmissibleLeftIdeal S) : FuzzyLeftIdeal S :=
  ⟨fiberSup (L : Set (S × Semigroup.InfSemigroup unitInterval)),
    isFuzzyLeftIdeal_iff.mp (isFuzzyLeftIdeal_fiberSup_of_admissible L)⟩

theorem coe_psiLeftInv (L : AdmissibleLeftIdeal S) :
    (psiLeftInv L : S → unitInterval) =
      fiberSup (L : Set (S × Semigroup.InfSemigroup unitInterval)) := by
  exact FuzzyLeftIdeal.coe_mk _ _

@[simp] theorem psiLeftInv_apply (L : AdmissibleLeftIdeal S) (b : S) :
    psiLeftInv L b = fiberSup (L : Set (S × Semigroup.InfSemigroup unitInterval)) b :=
  congrFun (coe_psiLeftInv L) b

theorem psiLeftInv_psiLeft (f : FuzzyLeftIdeal S) : psiLeftInv (psiLeft f) = f := by
  ext b
  rw [psiLeftInv_apply, coe_psiLeft, fiberSup_hypograph]

theorem psiLeft_psiLeftInv (L : AdmissibleLeftIdeal S) : psiLeft (psiLeftInv L) = L := by
  ext p
  rw [mem_psiLeft_iff, psiLeftInv_apply, AdmissibleLeftIdeal.coe_eq_carrier,
    AdmissibleLeftIdeal.mem_iff, L.conds.mem_iff_le_fiberSup]

theorem psiLeft_injective : Function.Injective (psiLeft (S := S)) :=
  Function.LeftInverse.injective psiLeftInv_psiLeft

theorem psiLeft_surjective : Function.Surjective (psiLeft (S := S)) :=
  Function.RightInverse.surjective psiLeft_psiLeftInv

/-- The restriction $\Psi|_{\mathfrak{L}(S)} : \mathfrak{L}(S) \to L(S \times I)$ is bijective.
-/
theorem psiLeft_bijective : Function.Bijective (psiLeft (S := S)) :=
  ⟨psiLeft_injective, psiLeft_surjective⟩

theorem psiLeft_le_iff {f g : FuzzyLeftIdeal S} : psiLeft f ≤ psiLeft g ↔ f ≤ g := by
  refine ⟨fun h b ↦ ?_, fun h p hp ↦ ?_⟩
  · have hb : (b, ⟨f b⟩) ∈ psiLeft g := h (mem_psiLeft_iff.mpr le_rfl)
    exact mem_psiLeft_iff.mp hb
  · exact mem_psiLeft_iff.mpr ((mem_psiLeft_iff.mp hp).trans (h p.1))

/-- The restriction $\Psi|_{\mathfrak{R}(S)} : \mathfrak{R}(S) \to R(S \times I)$ sending a
fuzzy right ideal $f$ to the admissible right ideal $\mathfrak{R}(S, f)$. -/
def psiRight (f : FuzzyRightIdeal S) : AdmissibleRightIdeal S where
  carrier := hypograph f
  isRightIdeal := isRightIdealSet_hypograph f.isFuzzyRightIdeal
  conds := satisfiesHypographConds_hypograph f

@[simp] theorem coe_psiRight (f : FuzzyRightIdeal S) :
    (psiRight f : Set (S × Semigroup.InfSemigroup unitInterval)) = hypograph f := by
  exact AdmissibleRightIdeal.coe_mk _ _ _

@[simp] theorem mem_psiRight_iff {f : FuzzyRightIdeal S}
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ psiRight f ↔ p.2.val ≤ f p.1 := by
  rw [← SetLike.mem_coe, coe_psiRight, mem_hypograph_iff]

theorem psiRight_toAdmissibleSubsemigroup (f : FuzzyRightIdeal S) :
    (psiRight f).toAdmissibleSubsemigroup = psi f.toFuzzySubsemigroup := by
  ext p
  rw [AdmissibleRightIdeal.mem_toAdmissibleSubsemigroup_iff, mem_psiRight_iff, mem_psi_iff,
    FuzzyRightIdeal.toFuzzySubsemigroup_apply]

/-- The fiber supremum of an admissible right ideal $R \in R(S \times I)$ is a fuzzy right ideal
of $S$. -/
theorem isFuzzyRightIdeal_fiberSup_of_admissible (R : AdmissibleRightIdeal S) :
    IsFuzzyRightIdeal (fiberSup (R : Set (S × Semigroup.InfSemigroup unitInterval))) := by
  rw [isFuzzyRightIdeal_iff, AdmissibleRightIdeal.coe_eq_carrier]
  intro a b
  have ha : (a, ⟨fiberSup R.carrier a⟩) ∈ R.carrier := R.conds.fiberSup_mem a
  have hab : (a * b, ⟨fiberSup R.carrier a⟩) ∈ R.carrier := by
    have hmul := (Semigroup.isRightIdealSet_iff.mp R.isRightIdeal)
      (a, ⟨fiberSup R.carrier a⟩) (b, ⟨1⟩) ha
    rw [prod_infSemigroup_mul, inf_eq_left.mpr unitInterval.le_one'] at hmul
    exact hmul
  exact le_fiberSup_of_mem hab

/-- The inverse map $R(S \times I) \to \mathfrak{R}(S)$ sending an admissible right ideal to its
fiber-supremum fuzzy right ideal. -/
noncomputable def psiRightInv (R : AdmissibleRightIdeal S) : FuzzyRightIdeal S :=
  ⟨fiberSup (R : Set (S × Semigroup.InfSemigroup unitInterval)),
    isFuzzyRightIdeal_iff.mp (isFuzzyRightIdeal_fiberSup_of_admissible R)⟩

theorem coe_psiRightInv (R : AdmissibleRightIdeal S) :
    (psiRightInv R : S → unitInterval) =
      fiberSup (R : Set (S × Semigroup.InfSemigroup unitInterval)) := by
  exact FuzzyRightIdeal.coe_mk _ _

@[simp] theorem psiRightInv_apply (R : AdmissibleRightIdeal S) (b : S) :
    psiRightInv R b = fiberSup (R : Set (S × Semigroup.InfSemigroup unitInterval)) b :=
  congrFun (coe_psiRightInv R) b

theorem psiRightInv_psiRight (f : FuzzyRightIdeal S) : psiRightInv (psiRight f) = f := by
  ext b
  rw [psiRightInv_apply, coe_psiRight, fiberSup_hypograph]

theorem psiRight_psiRightInv (R : AdmissibleRightIdeal S) : psiRight (psiRightInv R) = R := by
  ext p
  rw [mem_psiRight_iff, psiRightInv_apply, AdmissibleRightIdeal.coe_eq_carrier,
    AdmissibleRightIdeal.mem_iff, R.conds.mem_iff_le_fiberSup]

theorem psiRight_injective : Function.Injective (psiRight (S := S)) :=
  Function.LeftInverse.injective psiRightInv_psiRight

theorem psiRight_surjective : Function.Surjective (psiRight (S := S)) :=
  Function.RightInverse.surjective psiRight_psiRightInv

/-- The restriction $\Psi|_{\mathfrak{R}(S)} : \mathfrak{R}(S) \to R(S \times I)$ is bijective.
-/
theorem psiRight_bijective : Function.Bijective (psiRight (S := S)) :=
  ⟨psiRight_injective, psiRight_surjective⟩

theorem psiRight_le_iff {f g : FuzzyRightIdeal S} : psiRight f ≤ psiRight g ↔ f ≤ g := by
  refine ⟨fun h b ↦ ?_, fun h p hp ↦ ?_⟩
  · have hb : (b, ⟨f b⟩) ∈ psiRight g := h (mem_psiRight_iff.mpr le_rfl)
    exact mem_psiRight_iff.mp hb
  · exact mem_psiRight_iff.mpr ((mem_psiRight_iff.mp hp).trans (h p.1))

end OneSidedIdealCorrespondences

/-- The equivalence $\mathfrak{L}(S) \simeq L(S \times I)$ between fuzzy left ideals of $S$ and
admissible left ideals of $S \times I$. -/
noncomputable def psiLeftEquiv (S : Type*) [Semigroup S] :
    FuzzyLeftIdeal S ≃ AdmissibleLeftIdeal S where
  toFun := psiLeft
  invFun := psiLeftInv
  left_inv := psiLeftInv_psiLeft
  right_inv := psiLeft_psiLeftInv

@[simp] theorem psiLeftEquiv_apply {S : Type*} [Semigroup S] (f : FuzzyLeftIdeal S) :
    psiLeftEquiv S f = psiLeft f := by rfl

@[simp] theorem psiLeftEquiv_symm_apply {S : Type*} [Semigroup S] (L : AdmissibleLeftIdeal S) :
    (psiLeftEquiv S).symm L = psiLeftInv L := by rfl

/-- The equivalence $\mathfrak{R}(S) \simeq R(S \times I)$ between fuzzy right ideals of $S$ and
admissible right ideals of $S \times I$. -/
noncomputable def psiRightEquiv (S : Type*) [Semigroup S] :
    FuzzyRightIdeal S ≃ AdmissibleRightIdeal S where
  toFun := psiRight
  invFun := psiRightInv
  left_inv := psiRightInv_psiRight
  right_inv := psiRight_psiRightInv

@[simp] theorem psiRightEquiv_apply {S : Type*} [Semigroup S] (f : FuzzyRightIdeal S) :
    psiRightEquiv S f = psiRight f := by rfl

@[simp] theorem psiRightEquiv_symm_apply {S : Type*} [Semigroup S]
    (R : AdmissibleRightIdeal S) :
    (psiRightEquiv S).symm R = psiRightInv R := by rfl

/-! ### 4. Factorization Lemma and Bijection for Fuzzy Quasi-Ideals -/

section FuzzyQuasiIdealLemmas
variable {S : Type*} [Semigroup S]

/-- For a fuzzy quasi-ideal $q$ and any family of factorizations $a = b_i c_i$ ($i \in J$), either
$q(b_i) \le q(a)$ for all $i \in J$ or $q(c_i) \le q(a)$ for all $i \in J$. -/
theorem IsFuzzyQuasiIdeal.le_of_mul_eq_family {q : S → unitInterval}
    (hq : IsFuzzyQuasiIdeal q) {a : S} {J : Type*} {b c : J → S}
    (hfac : ∀ i : J, a = b i * c i) :
    (∀ i : J, q (b i) ≤ q a) ∨ (∀ i : J, q (c i) ≤ q a) := by
  have hB : ⨆ i : J, q (b i) ≤ fuzzyComp q (fullFuzzy S) a :=
    iSup_le fun i ↦ le_fuzzyComp_fullFuzzy_of_mul_eq q (hfac i).symm
  have hC : ⨆ i : J, q (c i) ≤ fuzzyComp (fullFuzzy S) q a :=
    iSup_le fun i ↦ le_fullFuzzy_fuzzyComp_of_mul_eq q (hfac i).symm
  have hle : (⨆ i : J, q (b i)) ⊓ (⨆ i : J, q (c i)) ≤ q a :=
    (inf_le_inf hB hC).trans (isFuzzyQuasiIdeal_iff_forall.mp hq a)
  rcases le_total (⨆ i : J, q (b i)) (⨆ i : J, q (c i)) with hBC | hCB
  · rw [inf_eq_left.mpr hBC] at hle
    exact Or.inl fun i ↦ (le_iSup (fun j ↦ q (b j)) i).trans hle
  · rw [inf_eq_right.mpr hCB] at hle
    exact Or.inr fun i ↦ (le_iSup (fun j ↦ q (c j)) i).trans hle

/-- The hypograph $\mathfrak{Q}(S, q) = \{(a, x) \in S \times I : x \le q(a)\}$ of a fuzzy
quasi-ideal $q$ is a quasi-ideal of $S \times I$. -/
theorem isQuasiIdeal_hypograph {q : S → unitInterval} (hq : IsFuzzyQuasiIdeal q) :
    Semigroup.IsQuasiIdeal (hypograph q) := by
  refine Semigroup.isQuasiIdeal_iff_forall.mpr fun a b s t ha hb heq ↦ ?_
  have ha' : a.2.val ≤ q a.1 := mem_hypograph_iff.mp ha
  have hb' : b.2.val ≤ q b.1 := mem_hypograph_iff.mp hb
  have hfst : a.1 * s.1 = t.1 * b.1 := congrArg Prod.fst heq
  have hfac : ∀ i : Bool, a.1 * s.1 = (bif i then a.1 else t.1) * (bif i then s.1 else b.1) := by
    intro i
    cases i
    · exact hfst
    · rfl
  rw [mem_hypograph_iff]
  rcases hq.le_of_mul_eq_family hfac with hL | hR
  · have hqa : q a.1 ≤ q (a.1 * s.1) := hL true
    simp only [Prod.fst_mul, Prod.snd_mul, Semigroup.InfSemigroup.mul_val]
    exact (inf_le_left.trans ha').trans hqa
  · have hqb : q b.1 ≤ q (a.1 * s.1) := hR false
    rw [heq]
    simp only [Prod.fst_mul, Prod.snd_mul, Semigroup.InfSemigroup.mul_val, ← hfst]
    exact (inf_le_right.trans hb').trans hqb

/-- The characteristic fuzzy subset $\chi_Q$ of a subset $Q \subseteq S$ is a fuzzy quasi-ideal
if and only if $Q$ is a quasi-ideal of $S$. -/
theorem isFuzzyQuasiIdeal_fuzzyChar_iff {Q : Set S} :
    IsFuzzyQuasiIdeal (fuzzyChar Q) ↔ Semigroup.IsQuasiIdeal Q := by
  rw [isFuzzyQuasiIdeal_iff_mul_eq, Semigroup.isQuasiIdeal_iff_forall]
  refine ⟨fun hq a b s t ha hb heq ↦ ?_, fun hQ a b₁ c₁ b₂ c₂ h₁ h₂ ↦ ?_⟩
  · have hle := hq (a * s) a s t b rfl heq.symm
    rw [fuzzyChar_apply_of_mem ha, fuzzyChar_apply_of_mem hb, inf_idem] at hle
    exact fuzzyChar_apply_eq_one_iff.mp (le_antisymm unitInterval.le_one' hle)
  · by_cases hb₁ : b₁ ∈ Q
    · by_cases hc₂ : c₂ ∈ Q
      · have ha : a ∈ Q := h₁ ▸ hQ hb₁ hc₂ (h₁.trans h₂.symm)
        rw [fuzzyChar_apply_of_mem ha]
        exact unitInterval.le_one'
      · rw [fuzzyChar_apply_of_notMem hc₂, inf_eq_right.mpr unitInterval.nonneg']
        exact unitInterval.nonneg'
    · rw [fuzzyChar_apply_of_notMem hb₁, inf_eq_left.mpr unitInterval.nonneg']
      exact unitInterval.nonneg'

end FuzzyQuasiIdealLemmas

universe u

section QuasiIdealConds
variable {S : Type u} [Semigroup S]

/-- The admissibility conditions on a subset $Q \subseteq S \times I$ characterizing hypographs of
fuzzy quasi-ideals: the hypograph conditions together with the uniform factorization bound on
fiber suprema. -/
def SatisfiesQuasiIdealConds (Q : Set (S × Semigroup.InfSemigroup unitInterval)) : Prop :=
  SatisfiesHypographConds Q ∧
    ∀ (a : S) (J : Type u) (b c : J → S), (∀ i : J, a = b i * c i) →
      (∀ i : J, fiberSup Q (b i) ≤ fiberSup Q a) ∨
        (∀ i : J, fiberSup Q (c i) ≤ fiberSup Q a)

lemma satisfiesQuasiIdealConds_def (Q : Set (S × Semigroup.InfSemigroup unitInterval)) :
    SatisfiesQuasiIdealConds Q =
      (SatisfiesHypographConds Q ∧
        ∀ (a : S) (J : Type u) (b c : J → S), (∀ i : J, a = b i * c i) →
          (∀ i : J, fiberSup Q (b i) ≤ fiberSup Q a) ∨
            (∀ i : J, fiberSup Q (c i) ≤ fiberSup Q a)) := by rfl

@[simp] theorem satisfiesQuasiIdealConds_iff
    {Q : Set (S × Semigroup.InfSemigroup unitInterval)} :
    SatisfiesQuasiIdealConds Q ↔
      SatisfiesHypographConds Q ∧
        ∀ (a : S) (J : Type u) (b c : J → S), (∀ i : J, a = b i * c i) →
          (∀ i : J, fiberSup Q (b i) ≤ fiberSup Q a) ∨
            (∀ i : J, fiberSup Q (c i) ≤ fiberSup Q a) := Iff.rfl

theorem SatisfiesQuasiIdealConds.satisfiesHypographConds
    {Q : Set (S × Semigroup.InfSemigroup unitInterval)} (hQ : SatisfiesQuasiIdealConds Q) :
    SatisfiesHypographConds Q := hQ.1

theorem SatisfiesQuasiIdealConds.le_of_mul_eq_family
    {Q : Set (S × Semigroup.InfSemigroup unitInterval)} (hQ : SatisfiesQuasiIdealConds Q)
    {a : S} {J : Type u} {b c : J → S} (hfac : ∀ i : J, a = b i * c i) :
    (∀ i : J, fiberSup Q (b i) ≤ fiberSup Q a) ∨
      (∀ i : J, fiberSup Q (c i) ≤ fiberSup Q a) :=
  hQ.2 a J b c hfac

/-- The hypograph of a fuzzy quasi-ideal satisfies `SatisfiesQuasiIdealConds`. -/
theorem satisfiesQuasiIdealConds_hypograph {q : S → unitInterval} (hq : IsFuzzyQuasiIdeal q) :
    SatisfiesQuasiIdealConds (hypograph q) := by
  rw [satisfiesQuasiIdealConds_iff]
  refine ⟨satisfiesHypographConds_hypograph q, fun a J b c hfac ↦ ?_⟩
  simp only [fiberSup_hypograph]
  exact hq.le_of_mul_eq_family hfac

/-- Any subset $Q \subseteq S \times I$ satisfying `SatisfiesQuasiIdealConds` has a fuzzy
quasi-ideal as its fiber supremum. -/
theorem isFuzzyQuasiIdeal_fiberSup_of_conds
    {Q : Set (S × Semigroup.InfSemigroup unitInterval)} (hQ : SatisfiesQuasiIdealConds Q) :
    IsFuzzyQuasiIdeal (fiberSup Q) := by
  rw [isFuzzyQuasiIdeal_iff_forall]
  intro a
  let J : Type u := {p : S × S // p.1 * p.2 = a}
  rcases hQ.le_of_mul_eq_family (a := a) (J := J) (b := fun p ↦ p.1.1) (c := fun p ↦ p.1.2)
      (fun p ↦ p.2.symm) with hL | hR
  · exact inf_le_left.trans
      (fuzzyComp_fullFuzzy_apply_le_iff.mpr fun x y hxy ↦ hL ⟨(x, y), hxy⟩)
  · exact inf_le_right.trans
      (fullFuzzy_fuzzyComp_apply_le_iff.mpr fun x y hxy ↦ hR ⟨(x, y), hxy⟩)

end QuasiIdealConds

/-- An admissible quasi-ideal of $S \times I$: a quasi-ideal satisfying
`SatisfiesQuasiIdealConds`. -/
@[ext] structure AdmissibleQuasiIdeal (S : Type u) [Semigroup S] where
  /-- The underlying subset of $S \times I$. -/
  carrier : Set (S × Semigroup.InfSemigroup unitInterval)
  /-- The quasi-ideal property in $S \times I$. -/
  isQuasiIdeal' : Semigroup.IsQuasiIdeal carrier
  /-- The hypograph and factorization admissibility conditions on the carrier. -/
  conds : SatisfiesQuasiIdealConds carrier

namespace AdmissibleQuasiIdeal
variable {S : Type u} [Semigroup S]

/-- `SetLike` instance on `AdmissibleQuasiIdeal S`. -/
instance instSetLike :
    SetLike (AdmissibleQuasiIdeal S) (S × Semigroup.InfSemigroup unitInterval) where
  coe Q := Q.carrier
  coe_injective _ _ h := AdmissibleQuasiIdeal.ext h

/-- Partial order on `AdmissibleQuasiIdeal S` by inclusion. -/
instance instPartialOrder : PartialOrder (AdmissibleQuasiIdeal S) :=
  .ofSetLike (AdmissibleQuasiIdeal S)

theorem coe_eq_carrier (Q : AdmissibleQuasiIdeal S) :
    (Q : Set (S × Semigroup.InfSemigroup unitInterval)) = Q.carrier := by rfl

theorem mem_iff {Q : AdmissibleQuasiIdeal S} {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ Q ↔ p ∈ Q.carrier := Iff.rfl

@[simp] theorem coe_mk (c : Set (S × Semigroup.InfSemigroup unitInterval))
    (hQ : Semigroup.IsQuasiIdeal c) (hc : SatisfiesQuasiIdealConds c) :
    ((⟨c, hQ, hc⟩ : AdmissibleQuasiIdeal S) :
      Set (S × Semigroup.InfSemigroup unitInterval)) = c := by rfl

@[simp] theorem mem_mk {c : Set (S × Semigroup.InfSemigroup unitInterval)}
    {hQ : Semigroup.IsQuasiIdeal c} {hc : SatisfiesQuasiIdealConds c}
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ (⟨c, hQ, hc⟩ : AdmissibleQuasiIdeal S) ↔ p ∈ c := Iff.rfl

theorem isQuasiIdeal (Q : AdmissibleQuasiIdeal S) :
    Semigroup.IsQuasiIdeal (Q : Set (S × Semigroup.InfSemigroup unitInterval)) :=
  Q.isQuasiIdeal'

theorem le_iff {Q₁ Q₂ : AdmissibleQuasiIdeal S} :
    Q₁ ≤ Q₂ ↔ (Q₁ : Set (S × Semigroup.InfSemigroup unitInterval)) ⊆ Q₂ := Iff.rfl

/-- View an admissible quasi-ideal as an admissible subsemigroup of $S \times I$. -/
def toAdmissibleSubsemigroup (Q : AdmissibleQuasiIdeal S) : AdmissibleSubsemigroup S where
  toSubsemigroup := Q.isQuasiIdeal'.toSubsemigroup
  conds := by
    rw [Semigroup.IsQuasiIdeal.coe_toSubsemigroup]
    exact Q.conds.satisfiesHypographConds

@[simp] theorem mem_toAdmissibleSubsemigroup_iff (Q : AdmissibleQuasiIdeal S)
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ Q.toAdmissibleSubsemigroup ↔ p ∈ Q := by
  rw [AdmissibleSubsemigroup.mem_iff]
  exact Semigroup.IsQuasiIdeal.mem_toSubsemigroup Q.isQuasiIdeal'

theorem coe_toAdmissibleSubsemigroup (Q : AdmissibleQuasiIdeal S) :
    (Q.toAdmissibleSubsemigroup : Set (S × Semigroup.InfSemigroup unitInterval)) =
      (Q : Set (S × Semigroup.InfSemigroup unitInterval)) := by
  rw [← AdmissibleSubsemigroup.coe_toSubsemigroup]
  exact Semigroup.IsQuasiIdeal.coe_toSubsemigroup Q.isQuasiIdeal'

theorem toAdmissibleSubsemigroup_injective :
    Function.Injective (toAdmissibleSubsemigroup (S := S)) :=
  fun _ _ h ↦ SetLike.ext fun p ↦ by
    have hp := SetLike.ext_iff.mp h p
    simpa [mem_toAdmissibleSubsemigroup_iff] using hp

end AdmissibleQuasiIdeal

section QuasiIdealCorrespondence
variable {S : Type u} [Semigroup S]

/-- The restriction $\Psi|_{\mathfrak{Q}(S)} : \mathfrak{Q}(S) \to Q(S \times I)$ sending a
fuzzy quasi-ideal $q$ to the admissible quasi-ideal $\mathfrak{Q}(S, q)$. -/
def psiQuasi (q : FuzzyQuasiIdeal S) : AdmissibleQuasiIdeal S where
  carrier := hypograph q
  isQuasiIdeal' := isQuasiIdeal_hypograph q.isFuzzyQuasiIdeal
  conds := satisfiesQuasiIdealConds_hypograph q.isFuzzyQuasiIdeal

@[simp] theorem coe_psiQuasi (q : FuzzyQuasiIdeal S) :
    (psiQuasi q : Set (S × Semigroup.InfSemigroup unitInterval)) = hypograph q := by rfl

@[simp] theorem mem_psiQuasi_iff {q : FuzzyQuasiIdeal S}
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ psiQuasi q ↔ p.2.val ≤ q p.1 := by
  rw [← SetLike.mem_coe, coe_psiQuasi, mem_hypograph_iff]

theorem psiQuasi_toAdmissibleSubsemigroup (q : FuzzyQuasiIdeal S) :
    (psiQuasi q).toAdmissibleSubsemigroup = psi q.toFuzzySubsemigroup := by
  ext p
  rw [AdmissibleQuasiIdeal.mem_toAdmissibleSubsemigroup_iff, mem_psiQuasi_iff, mem_psi_iff,
    FuzzyQuasiIdeal.toFuzzySubsemigroup_apply]

/-- The inverse map $Q(S \times I) \to \mathfrak{Q}(S)$ sending an admissible quasi-ideal to its
fiber-supremum fuzzy quasi-ideal. -/
noncomputable def psiQuasiInv (Q : AdmissibleQuasiIdeal S) : FuzzyQuasiIdeal S :=
  ⟨fiberSup (Q : Set (S × Semigroup.InfSemigroup unitInterval)), by
    rw [AdmissibleQuasiIdeal.coe_eq_carrier]
    exact isFuzzyQuasiIdeal_fiberSup_of_conds Q.conds⟩

theorem coe_psiQuasiInv (Q : AdmissibleQuasiIdeal S) :
    (psiQuasiInv Q : S → unitInterval) =
      fiberSup (Q : Set (S × Semigroup.InfSemigroup unitInterval)) := by
  exact FuzzyQuasiIdeal.coe_mk _ _

@[simp] theorem psiQuasiInv_apply (Q : AdmissibleQuasiIdeal S) (b : S) :
    psiQuasiInv Q b = fiberSup (Q : Set (S × Semigroup.InfSemigroup unitInterval)) b :=
  congrFun (coe_psiQuasiInv Q) b

theorem psiQuasiInv_psiQuasi (q : FuzzyQuasiIdeal S) : psiQuasiInv (psiQuasi q) = q := by
  ext b
  rw [psiQuasiInv_apply, coe_psiQuasi, fiberSup_hypograph]

theorem psiQuasi_psiQuasiInv (Q : AdmissibleQuasiIdeal S) : psiQuasi (psiQuasiInv Q) = Q := by
  apply SetLike.ext
  intro p
  rw [mem_psiQuasi_iff, psiQuasiInv_apply, AdmissibleQuasiIdeal.coe_eq_carrier,
    AdmissibleQuasiIdeal.mem_iff, Q.conds.satisfiesHypographConds.mem_iff_le_fiberSup]

theorem psiQuasi_injective : Function.Injective (psiQuasi (S := S)) :=
  Function.LeftInverse.injective psiQuasiInv_psiQuasi

theorem psiQuasi_surjective : Function.Surjective (psiQuasi (S := S)) :=
  Function.RightInverse.surjective psiQuasi_psiQuasiInv

/-- The restriction $\Psi|_{\mathfrak{Q}(S)} : \mathfrak{Q}(S) \to Q(S \times I)$ is bijective.
-/
theorem psiQuasi_bijective : Function.Bijective (psiQuasi (S := S)) :=
  ⟨psiQuasi_injective, psiQuasi_surjective⟩

theorem psiQuasi_le_iff {q₁ q₂ : FuzzyQuasiIdeal S} :
    psiQuasi q₁ ≤ psiQuasi q₂ ↔ q₁ ≤ q₂ := by
  refine ⟨fun h b ↦ ?_, fun h p hp ↦ ?_⟩
  · have hb : (b, ⟨q₁ b⟩) ∈ psiQuasi q₂ := h (mem_psiQuasi_iff.mpr le_rfl)
    exact mem_psiQuasi_iff.mp hb
  · exact mem_psiQuasi_iff.mpr ((mem_psiQuasi_iff.mp hp).trans (h p.1))

end QuasiIdealCorrespondence

/-- The equivalence $\mathfrak{Q}(S) \simeq Q(S \times I)$ between fuzzy quasi-ideals of $S$ and
admissible quasi-ideals of $S \times I$. -/
noncomputable def psiQuasiEquiv (S : Type u) [Semigroup S] :
    FuzzyQuasiIdeal S ≃ AdmissibleQuasiIdeal S where
  toFun := psiQuasi
  invFun := psiQuasiInv
  left_inv := psiQuasiInv_psiQuasi
  right_inv := psiQuasi_psiQuasiInv

@[simp] theorem psiQuasiEquiv_apply {S : Type u} [Semigroup S] (q : FuzzyQuasiIdeal S) :
    psiQuasiEquiv S q = psiQuasi q := by rfl

@[simp] theorem psiQuasiEquiv_symm_apply {S : Type u} [Semigroup S]
    (Q : AdmissibleQuasiIdeal S) :
    (psiQuasiEquiv S).symm Q = psiQuasiInv Q := by rfl

end Papers.arxiv_2310_06728
