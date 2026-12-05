module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00060.Expressiveness
public import Papers.arxiv_2304_00060.HereditaryHarrop
import Mathlib.Tactic.FinCases

/-!
# Chapter 3 Hospital Policies and Chapter 5 Needham–Schroeder Protocol

This module formalizes the two main running case studies of Harald Ruess and Natarajan Shankar,
*Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`):

1. **Chapter 3 Hospital Medical-Records Policies (`main.tex:581-678`, Figs. 1–2)**:
   - Literal Figure 1 policies (`a₁`–`a₄`, `b₁`–`b₃`, `c₁`) together with a finite Kripke
     countermodel proving that literal `a₄` (`main.tex:595-596`, with `∧` on `A`'s attestations
     and `∨` on `Z₁, Z₂`'s attestations) does not entail `A ▷ isHospital(B)` or
     `A ▷ readMedRec(Alice, Peter)`.
   - The repaired rule `a₄'` matching the paper's own derivation (`main.tex:646-649`, with `∨` on
     `A`'s attestations and `∧` on `Z₁, Z₂`'s attestations), proving `A ▷ readMedRec(Alice, Peter)`
     in Cyberlogic (bridging `a₂` and `a₃` via lax monadic bind).
   - Figure 2 CA/HMO delegation policies (`ca₁`, `hmo₁`, `main.tex:666-678`).
2. **Chapter 5 Needham–Schroeder Protocol (`main.tex:889-954`)**:
   - The hereditary Harrop program `nspProgram A B` (`main.tex:908-910`), its 5-step uniform proof
     `nsp_uniform_proof` and Cyberlogic derivation `nsp_derivable` (`main.tex:913-933`).
   - The epistemic secrecy specification `nspSecrecySpec` (`main.tex:940-944`), a Kripke
     countermodel proving non-entailment `nsp_not_entails_secrecy` (`main.tex:938`), and the
     inductive secrecy invariant theorem `nsp_secrecy_of_invariant` (`main.tex:946`).

## Main definitions

- `hospitalSig`, `hospA1`, `hospA2`, `hospA3`, `hospA4Literal`, `hospA4Repaired`, `hospB1`,
  `hospB2`, `hospB3`, `hospC1`, `hospCA1`, `hospHMO1`.
- `nspSig`, `nspProgram`, `nspHa`, `NSPMessage`, `nspRoundMessages`, `nspSecrecySpec`.

## Main results

- `hospital_literal_not_derivable_isHospitalB`, `hospital_literal_not_derivable`.
- `hospital_repaired_isHospitalB`, `hospital_repaired_isPhysicianOf`,
  `hospital_repaired_derivable`.
- `hmo_derives_isHospital`, `ca_derives_isHospital`, `ca_authority_isHospital`.
- `nsp_uniform_proof`, `nsp_derivable`, `nsp_not_entails_secrecy`, `nsp_secrecy_of_invariant`.
-/

public section

namespace Papers.arxiv_2304_00060

/-! ### Chapter 3: Hospital Medical-Records Scenario (`main.tex:581-678`, Figs. 1–2) -/

/-- Sorts for the Chapter 3 hospital access-control signature (`main.tex:585-608`). -/
inductive HospitalSort : Type where
  /-- Principal / hospital sort (`Hospital` / `Principal`). -/
  | principal : HospitalSort
  /-- Physician sort (`Physician`). -/
  | physician : HospitalSort
  /-- Patient sort (`Patient`). -/
  | patient : HospitalSort
  deriving DecidableEq

/-- Principal constants for Figures 1–2 (`A`, `B`, `C`, `CA`, `HMO`). -/
inductive HospitalPrincipal : Type where
  /-- Hospital `A`. -/
  | hospA : HospitalPrincipal
  /-- Hospital `B`. -/
  | hospB : HospitalPrincipal
  /-- Hospital `C`. -/
  | hospC : HospitalPrincipal
  /-- Top-level certification authority `CA`. -/
  | ca : HospitalPrincipal
  /-- Health maintenance organization `HMO`. -/
  | hmo : HospitalPrincipal
  deriving DecidableEq

/-- Arity profile `(Physician, Patient)` for `isPhysicianOf` and `readMedRec`. -/
@[expose]
def physPatProfile : Fin 2 → HospitalSort
  | ⟨0, _⟩ => .physician
  | ⟨1, _⟩ => .patient

/-- Relation symbols for the Chapter 3 hospital signature (`main.tex:585-678`). -/
inductive HospitalRel : (n : ℕ) → (Fin n → HospitalSort) → Type where
  /-- Unary hospital predicate `isHospital(h)`. -/
  | isHospital : HospitalRel 1 (fun _ ↦ .principal)
  /-- Binary physician–patient relation `isPhysicianOf(x, y)`. -/
  | isPhysicianOf : HospitalRel 2 physPatProfile
  /-- Binary medical-record access permission `readMedRec(x, y)`. -/
  | readMedRec : HospitalRel 2 physPatProfile
  /-- Binary equality relation `h₁ = h₂` on principals/hospitals. -/
  | eqHosp : HospitalRel 2 (fun _ ↦ .principal)

/-- Multi-sorted signature for Chapter 3 Figures 1–2 (`Alice : Physician`, `Peter : Patient`). -/
abbrev hospitalSig : Signature.{0} where
  SortId := HospitalSort
  principalSort := HospitalSort.principal
  Const
    | .principal => HospitalPrincipal
    | .physician => Unit
    | .patient => Unit
  Func _ _ _ := PEmpty
  Rel := HospitalRel

/-- Helper pairing a physician term and a patient term into `physPatProfile` arguments. -/
@[expose]
def physPatArgs {ctx : List HospitalSort}
    (x : Term hospitalSig ctx .physician) (y : Term hospitalSig ctx .patient) :
    (i : Fin 2) → Term hospitalSig ctx (physPatProfile i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- Helper pairing two principal terms into binary homogeneous arguments. -/
@[expose]
def pairHospArgs {ctx : List HospitalSort}
    (x y : Term hospitalSig ctx .principal) : Fin 2 → Term hospitalSig ctx .principal
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- Atomic formula `isHospital(h)`. -/
@[expose]
def isHospitalF {ctx : List HospitalSort} (h : Term hospitalSig ctx .principal) :
    Formula hospitalSig ctx :=
  .rel HospitalRel.isHospital (fun _ ↦ h)

/-- Atomic formula `isPhysicianOf(x, y)`. -/
@[expose]
def isPhysicianOfF {ctx : List HospitalSort}
    (x : Term hospitalSig ctx .physician) (y : Term hospitalSig ctx .patient) :
    Formula hospitalSig ctx :=
  .rel HospitalRel.isPhysicianOf (physPatArgs x y)

/-- Atomic formula `readMedRec(x, y)`. -/
@[expose]
def readMedRecF {ctx : List HospitalSort}
    (x : Term hospitalSig ctx .physician) (y : Term hospitalSig ctx .patient) :
    Formula hospitalSig ctx :=
  .rel HospitalRel.readMedRec (physPatArgs x y)

/-- Atomic formula `h₁ = h₂` on hospital principals. -/
@[expose]
def eqHospF {ctx : List HospitalSort}
    (h₁ h₂ : Term hospitalSig ctx .principal) : Formula hospitalSig ctx :=
  .rel HospitalRel.eqHosp (pairHospArgs h₁ h₂)

/-- Constant term for principal `p` in `hospitalSig`. -/
@[expose]
def hospTerm {ctx : List HospitalSort} (p : HospitalPrincipal) : PrincipalTerm hospitalSig ctx :=
  @Term.const hospitalSig ctx HospitalSort.principal p

/-- Constant term `Alice : Physician`. -/
@[expose]
def aliceTerm {ctx : List HospitalSort} : Term hospitalSig ctx .physician :=
  @Term.const hospitalSig ctx HospitalSort.physician ()

/-- Constant term `Peter : Patient`. -/
@[expose]
def peterTerm {ctx : List HospitalSort} : Term hospitalSig ctx .patient :=
  @Term.const hospitalSig ctx HospitalSort.patient ()

/-- Rule `a₁ : A ▷ isHospital(C)` (`main.tex:586`). -/
@[expose]
def hospA1 : Sentence hospitalSig :=
  .attest (hospTerm .hospA) (isHospitalF (hospTerm .hospC))

/-- Rule `a₂ : ∀ X Y, isPhysicianOf(X, Y) ⇒ A ▷ readMedRec(X, Y)` (`main.tex:587-589`). -/
@[expose]
def hospA2 : Sentence hospitalSig :=
  .all .physician (.all .patient
    (.imp (isPhysicianOfF (.var (.succ .zero)) (.var .zero))
          (.attest (hospTerm .hospA) (readMedRecF (.var (.succ .zero)) (.var .zero)))))

/-- Rule `a₃ : ∀ X Y Z, (A ▷ isHospital(Z)) ∧ (Z ▷ isPhysicianOf(X, Y)) ⇒ A ▷ isPhysicianOf(X, Y)`
(`main.tex:590-593`). -/
@[expose]
def hospA3 : Sentence hospitalSig :=
  .all .physician (.all .patient (.all .principal
    (.imp (.and (.attest (hospTerm .hospA) (isHospitalF (.var .zero)))
                (.attest (.var .zero)
                  (isPhysicianOfF (.var (.succ (.succ .zero))) (.var (.succ .zero)))))
          (.attest (hospTerm .hospA)
            (isPhysicianOfF (.var (.succ (.succ .zero))) (.var (.succ .zero)))))))

/-- Literal Figure 1 rule `a₄` (`main.tex:594-597`):
`∀ H Z₁ Z₂, (Z₁ ≠ Z₂ ∧ Z₁ ≠ A ∧ Z₂ ≠ A) ∧ A ▷ (isHospital(Z₁) ∧ isHospital(Z₂)) ∧
((Z₁ ▷ isHospital(H)) ∨ (Z₂ ▷ isHospital(H))) ⇒ A ▷ isHospital(H)`. -/
@[expose]
def hospA4Literal : Sentence hospitalSig :=
  .all .principal (.all .principal (.all .principal
    (.imp
      (.and
        (.and (Formula.neg (eqHospF (.var (.succ .zero)) (.var .zero)))
          (.and (Formula.neg (eqHospF (.var (.succ .zero)) (hospTerm .hospA)))
                (Formula.neg (eqHospF (.var .zero) (hospTerm .hospA)))))
        (.and (.attest (hospTerm .hospA)
                (.and (isHospitalF (.var (.succ .zero))) (isHospitalF (.var .zero))))
              (.or (.attest (.var (.succ .zero)) (isHospitalF (.var (.succ (.succ .zero)))))
                   (.attest (.var .zero) (isHospitalF (.var (.succ (.succ .zero))))))))
      (.attest (hospTerm .hospA) (isHospitalF (.var (.succ (.succ .zero))))))))

/-- Repaired rule `a₄'` matching the paper's own derivation subgoals `?_5, ?_6, ?_7`
(`main.tex:644-650`):
`∀ H Z₁ Z₂, (Z₁ ≠ Z₂ ∧ Z₁ ≠ A ∧ Z₂ ≠ A) ∧ ((A ▷ isHospital(Z₁)) ∨ (A ▷ isHospital(Z₂))) ∧
((Z₁ ▷ isHospital(H)) ∧ (Z₂ ▷ isHospital(H))) ⇒ A ▷ isHospital(H)`. -/
@[expose]
def hospA4Repaired : Sentence hospitalSig :=
  .all .principal (.all .principal (.all .principal
    (.imp
      (.and
        (.and (Formula.neg (eqHospF (.var (.succ .zero)) (.var .zero)))
          (.and (Formula.neg (eqHospF (.var (.succ .zero)) (hospTerm .hospA)))
                (Formula.neg (eqHospF (.var .zero) (hospTerm .hospA)))))
        (.and (.or (.attest (hospTerm .hospA) (isHospitalF (.var (.succ .zero))))
                   (.attest (hospTerm .hospA) (isHospitalF (.var .zero))))
              (.and (.attest (.var (.succ .zero)) (isHospitalF (.var (.succ (.succ .zero)))))
                    (.attest (.var .zero) (isHospitalF (.var (.succ (.succ .zero))))))))
      (.attest (hospTerm .hospA) (isHospitalF (.var (.succ (.succ .zero))))))))

/-- Rule `b₁ : B ▷ isHospital(A)` (`main.tex:601`). -/
@[expose]
def hospB1 : Sentence hospitalSig :=
  .attest (hospTerm .hospB) (isHospitalF (hospTerm .hospA))

/-- Rule `b₂ : B ▷ isHospital(B)` (`main.tex:602`). -/
@[expose]
def hospB2 : Sentence hospitalSig :=
  .attest (hospTerm .hospB) (isHospitalF (hospTerm .hospB))

/-- Rule `b₃ : B ▷ isPhysicianOf(Alice, Peter)` (`main.tex:603`). -/
@[expose]
def hospB3 : Sentence hospitalSig :=
  .attest (hospTerm .hospB) (isPhysicianOfF aliceTerm peterTerm)

/-- Rule `c₁ : C ▷ isHospital(B)` (`main.tex:607`). -/
@[expose]
def hospC1 : Sentence hospitalSig :=
  .attest (hospTerm .hospC) (isHospitalF (hospTerm .hospB))

/-- Background distinctness theory (`main.tex:653`, `"all hospitals are not equal"`):
`B ≠ C`, `B ≠ A`, `C ≠ A`. -/
@[expose]
def hospBgDistinct : List (Sentence hospitalSig) :=
  [Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospC)),
   Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospA)),
   Formula.neg (eqHospF (hospTerm .hospC) (hospTerm .hospA))]

/-- Complete literal Figure 1 policy context (`Γ(A) ∪ Γ(B) ∪ Γ(C)` + hospital distinctness). -/
@[expose]
def hospitalLiteralPolicies : List (Sentence hospitalSig) :=
  [hospA1, hospA2, hospA3, hospA4Literal, hospB1, hospB2, hospB3, hospC1] ++ hospBgDistinct

/-- Complete repaired Figure 1 policy context (replacing `a₄` by `a₄'` from `main.tex:646-649`). -/
@[expose]
def hospitalRepairedPolicies : List (Sentence hospitalSig) :=
  [hospA1, hospA2, hospA3, hospA4Repaired, hospB1, hospB2, hospB3, hospC1] ++ hospBgDistinct

/-- Shared 4-world Kripke countermodel (`0 ≤ 1 ≤ 3`, `0 ≤ 2`) satisfying all literal Figure 1
policies and full hospital equality/distinctness while falsifying both `A ▷ isHospital(B)` and
`A ▷ readMedRec(Alice, Peter)`. -/
private abbrev hospitalCounterModel : KripkeModel.{0, 0} hospitalSig where
  World := Fin 4
  le w v := w = v ∨ w = 0 ∨ (w = 1 ∧ v = 3)
  le_refl _ := Or.inl rfl
  le_trans := by
    intro w u v h1 h2
    rcases h1 with rfl | rfl | ⟨rfl, rfl⟩
    · exact h2
    · exact Or.inr (Or.inl rfl)
    · rcases h2 with rfl | h0 | ⟨h1, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd h0 (by decide : (3 : Fin 4) ≠ 0)
      · exact absurd h1 (by decide : (3 : Fin 4) ≠ 1)
  Dom
    | .principal => HospitalPrincipal
    | .physician => Unit
    | .patient => Unit
  ExistsAt _ _ _ := True
  existsAt_mono _ _ := trivial
  constInterp {s} c := match s, c with
    | .principal, p => p
    | .physician, u => u
    | .patient, u => u
  const_existsAt _ {_} _ := trivial
  funcInterp f := nomatch f
  func_existsAt _ {_ _ _} f _ _ := nomatch f
  relInterp w {_ _} r ds := match r with
    | .isHospital =>
        if w = 1 then ds 0 = .hospC
        else if w = 2 then ds 0 = .hospA ∨ ds 0 = .hospB
        else if w = 3 then ds 0 = .hospB ∨ ds 0 = .hospC
        else False
    | .isPhysicianOf => w = 2
    | .readMedRec => False
    | .eqHosp => ds 0 = ds 1
  rel_mono := by
    intro w v _ _ r ds hwv hr
    cases r with
    | isHospital =>
      rcases hwv with rfl | rfl | ⟨rfl, rfl⟩
      · exact hr
      · simp at hr
      · simp only [Fin.isValue, show (1 : Fin 4) ≠ 3 by decide, ite_true, ite_false] at hr ⊢
        exact Or.inr hr
    | isPhysicianOf =>
      rcases hwv with rfl | rfl | ⟨rfl, rfl⟩
      · exact hr
      · exact absurd hr (by decide : (0 : Fin 4) ≠ 2)
      · exact absurd hr (by decide : (1 : Fin 4) ≠ 2)
    | readMedRec => exact hr
    | eqHosp => exact hr
  attestWorlds
    | .hospA => {1}
    | .hospB => {2}
    | .hospC => {3}
    | .ca | .hmo => ∅
  knowRel _ _ _ := True
  knowRel_of_le _ := trivial
  knowRel_trans _ _ := trivial
  knowRel_anti _ h := h
  existsAt_of_knowRel _ _ := trivial

/-- All formulas in `hospitalLiteralPolicies` hold at world `0` of `hospitalCounterModel`. -/
private lemma hospitalCounterModel_sat_literal :
    ∀ ψ ∈ hospitalLiteralPolicies,
      hospitalCounterModel.Sat 0 hospitalCounterModel.envNil ψ := by
  intro ψ hψ
  simp only [hospitalLiteralPolicies, hospBgDistinct, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hψ
  rcases hψ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
  · intro v _ hv
    have hv1 : v = 1 := hv
    subst hv1
    dsimp only [isHospitalF, hospTerm]
    rw [KripkeModel.sat_rel]
    rfl
  · intro v _ _ _ u _ _ _ w _ hphys x hwx hx
    have hx1 : x = 1 := hx
    have hw2 : w = 2 := hphys
    subst hx1; subst hw2
    rcases hwx with h | h | ⟨h, _⟩
    · exact absurd h (by decide : (2 : Fin 4) ≠ 1)
    · exact absurd h (by decide : (2 : Fin 4) ≠ 0)
    · exact absurd h (by decide : (2 : Fin 4) ≠ 1)
  · intro v _ _ _ u _ _ _ w _ z _ y _ ⟨hAz, hzPhys⟩ x hyx hx
    have hx1 : x = 1 := hx
    subst hx1
    have hy01 : y = 0 ∨ y = 1 := by
      rcases hyx with rfl | rfl | ⟨_, h⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd h (by decide : (1 : Fin 4) ≠ 3)
    have hZ : z = .hospC := by
      have h1 := hAz 1 (by rcases hy01 with rfl | rfl <;> simp) rfl
      exact h1
    subst hZ
    have h3 : (3 : Fin 4) = 2 :=
      hzPhys 3 (by rcases hy01 with rfl | rfl <;> simp) rfl
    exact absurd h3 (by decide : (3 : Fin 4) ≠ 2)
  · intro v _ _ _ u _ z₁ _ w _ z₂ _ y _ ⟨⟨hne12, _, _⟩, hA12, _⟩ x hyx hx
    have hx1 : x = 1 := hx
    subst hx1
    have hy01 : y = 0 ∨ y = 1 := by
      rcases hyx with rfl | rfl | ⟨_, h⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd h (by decide : (1 : Fin 4) ≠ 3)
    have h12 := hA12 1 (by rcases hy01 with rfl | rfl <;> simp) rfl
    have hz₁ : z₁ = .hospC := h12.1
    have hz₂ : z₂ = .hospC := h12.2
    exact False.elim (hne12 y (Or.inl rfl) (hz₁.trans hz₂.symm))
  · intro v _ hv
    have hv2 : v = 2 := hv; subst hv2
    exact Or.inl rfl
  · intro v _ hv
    have hv2 : v = 2 := hv; subst hv2
    exact Or.inr rfl
  · intro v _ hv
    exact hv
  · intro v _ hv
    have hv3 : v = 3 := hv; subst hv3
    exact Or.inl rfl
  · intro _ _ heq; exact nomatch heq
  · intro _ _ heq; exact nomatch heq
  · intro _ _ heq; exact nomatch heq

/-- Disproof of the literal Figure 1 intermediate query (`main.tex:595-596, 642`): the literal
policies of Figure 1 (even with full hospital distinctness) do not derive `A ▷ isHospital(B)`. -/
theorem hospital_literal_not_derivable_isHospitalB :
    ¬ Deriv hospitalSig hospitalLiteralPolicies
        (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB))) := by
  intro hd
  have hval := hospitalCounterModel.soundness hd 0 hospitalCounterModel.envNil
    (fun v ↦ nomatch v) hospitalCounterModel_sat_literal
  have h1 : hospitalCounterModel.Sat 1 hospitalCounterModel.envNil
      (isHospitalF (hospTerm .hospB)) :=
    hval 1 (Or.inr (Or.inl rfl)) rfl
  dsimp only [isHospitalF, hospTerm] at h1
  rw [KripkeModel.sat_rel] at h1
  exact nomatch h1

/-- Disproof of the literal Figure 1 main query (`main.tex:595-596, 622`): the literal policies
of Figure 1 do not derive `A ▷ readMedRec(Alice, Peter)`. -/
theorem hospital_literal_not_derivable :
    ¬ Deriv hospitalSig hospitalLiteralPolicies
        (.attest (hospTerm .hospA) (readMedRecF aliceTerm peterTerm)) := by
  intro hd
  have hval := hospitalCounterModel.soundness hd 0 hospitalCounterModel.envNil
    (fun v ↦ nomatch v) hospitalCounterModel_sat_literal
  exact hval 1 (Or.inr (Or.inl rfl)) rfl

/-- Substitution distributes over `eqHospF`. -/
private theorem subst_eqHospF {ctx ctx' : List HospitalSort} (σ : Subst hospitalSig ctx ctx')
    (p₁ p₂ : Term hospitalSig ctx .principal) :
    Formula.subst σ (eqHospF p₁ p₂) = eqHospF (Term.subst σ p₁) (Term.subst σ p₂) :=
  congrArg (Formula.rel (sig := hospitalSig) HospitalRel.eqHosp)
    (funext fun i ↦ by fin_cases i <;> rfl)

private theorem subst_isHospitalF {ctx ctx' : List HospitalSort} (σ : Subst hospitalSig ctx ctx')
    (p : Term hospitalSig ctx .principal) :
    Formula.subst σ (isHospitalF p) = isHospitalF (Term.subst σ p) := rfl

private theorem subst_isPhysicianOfF {ctx ctx' : List HospitalSort}
    (σ : Subst hospitalSig ctx ctx')
    (ph : Term hospitalSig ctx .physician) (pa : Term hospitalSig ctx .patient) :
    Formula.subst σ (isPhysicianOfF ph pa) =
      isPhysicianOfF (Term.subst σ ph) (Term.subst σ pa) :=
  congrArg (Formula.rel (sig := hospitalSig) HospitalRel.isPhysicianOf)
    (funext fun i ↦ by fin_cases i <;> rfl)

private theorem subst_readMedRecF {ctx ctx' : List HospitalSort} (σ : Subst hospitalSig ctx ctx')
    (ph : Term hospitalSig ctx .physician) (pa : Term hospitalSig ctx .patient) :
    Formula.subst σ (readMedRecF ph pa) = readMedRecF (Term.subst σ ph) (Term.subst σ pa) :=
  congrArg (Formula.rel (sig := hospitalSig) HospitalRel.readMedRec)
    (funext fun i ↦ by fin_cases i <;> rfl)

/-- Repaired Figure 1 subgoal `?_2 : A ▷ isHospital(B)` (`main.tex:642-653`). -/
theorem hospital_repaired_isHospitalB :
    Deriv hospitalSig hospitalRepairedPolicies
      (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB))) := by
  have ha4 : Deriv hospitalSig hospitalRepairedPolicies hospA4Repaired :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  have h1 := Deriv.allE (hospTerm .hospB) ha4
  have h2 := Deriv.allE (hospTerm .hospB) h1
  have h3 := Deriv.allE (hospTerm .hospC) h2
  have hinst : Deriv hospitalSig hospitalRepairedPolicies
      (.imp
        (.and
          (.and (Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospC)))
            (.and (Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospA)))
                  (Formula.neg (eqHospF (hospTerm .hospC) (hospTerm .hospA)))))
          (.and (.or (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB)))
                     (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospC))))
                (.and (.attest (hospTerm .hospB) (isHospitalF (hospTerm .hospB)))
                      (.attest (hospTerm .hospC) (isHospitalF (hospTerm .hospB))))))
        (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB)))) := by
    have hbody :
        Formula.subst (Subst.single (hospTerm (ctx := []) .hospC))
          (Formula.subst (Subst.lift HospitalSort.principal
              (Subst.single (hospTerm (ctx := []) .hospB)))
            (Formula.subst (Subst.lift HospitalSort.principal (Subst.lift HospitalSort.principal
              (Subst.single (hospTerm (ctx := []) .hospB))))
              (.imp
                (.and
                  (.and (Formula.neg (eqHospF (.var (.succ .zero)) (.var .zero)))
                    (.and (Formula.neg (eqHospF (.var (.succ .zero)) (hospTerm .hospA)))
                          (Formula.neg (eqHospF (.var .zero) (hospTerm .hospA)))))
                  (.and (.or (.attest (hospTerm .hospA) (isHospitalF (.var (.succ .zero))))
                             (.attest (hospTerm .hospA) (isHospitalF (.var .zero))))
                        (.and (.attest (.var (.succ .zero))
                                (isHospitalF (.var (.succ (.succ .zero)))))
                              (.attest (.var .zero)
                                (isHospitalF (.var (.succ (.succ .zero))))))))
                (.attest (hospTerm .hospA) (isHospitalF (.var (.succ (.succ .zero)))))))) =
        (.imp
          (.and
            (.and (Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospC)))
              (.and (Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospA)))
                    (Formula.neg (eqHospF (hospTerm .hospC) (hospTerm .hospA)))))
            (.and (.or (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB)))
                       (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospC))))
                  (.and (.attest (hospTerm .hospB) (isHospitalF (hospTerm .hospB)))
                        (.attest (hospTerm .hospC) (isHospitalF (hospTerm .hospB))))))
          (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB))) : Sentence hospitalSig) := by
      simp only [Formula.subst_imp, Formula.subst_and, Formula.subst_or, Formula.subst_neg,
        Formula.subst_attest, subst_eqHospF, subst_isHospitalF]
      rfl
    exact hbody ▸ h3
  have hbc : Deriv hospitalSig hospitalRepairedPolicies
      (Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospC))) :=
    Deriv.id _ (by simp [hospitalRepairedPolicies, hospBgDistinct])
  have hba : Deriv hospitalSig hospitalRepairedPolicies
      (Formula.neg (eqHospF (hospTerm .hospB) (hospTerm .hospA))) :=
    Deriv.id _ (by simp [hospitalRepairedPolicies, hospBgDistinct])
  have hca : Deriv hospitalSig hospitalRepairedPolicies
      (Formula.neg (eqHospF (hospTerm .hospC) (hospTerm .hospA))) :=
    Deriv.id _ (by simp [hospitalRepairedPolicies, hospBgDistinct])
  have ha1 : Deriv hospitalSig hospitalRepairedPolicies hospA1 :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  have hb2 : Deriv hospitalSig hospitalRepairedPolicies hospB2 :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  have hc1 : Deriv hospitalSig hospitalRepairedPolicies hospC1 :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  exact Deriv.mp hinst
    (Deriv.andR (Deriv.andR hbc (Deriv.andR hba hca))
      (Deriv.andR (Deriv.orR2 ha1) (Deriv.andR hb2 hc1)))

/-- Repaired Figure 1 subgoal `?_1 : A ▷ isPhysicianOf(Alice, Peter)` (`main.tex:628, 634-641`). -/
theorem hospital_repaired_isPhysicianOf :
    Deriv hospitalSig hospitalRepairedPolicies
      (.attest (hospTerm .hospA) (isPhysicianOfF aliceTerm peterTerm)) := by
  have ha3 : Deriv hospitalSig hospitalRepairedPolicies hospA3 :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  have h1 := Deriv.allE aliceTerm ha3
  have h2 := Deriv.allE peterTerm h1
  have h3 := Deriv.allE (hospTerm .hospB) h2
  have hinst : Deriv hospitalSig hospitalRepairedPolicies
      (.imp (.and (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB)))
                  (.attest (hospTerm .hospB) (isPhysicianOfF aliceTerm peterTerm)))
            (.attest (hospTerm .hospA) (isPhysicianOfF aliceTerm peterTerm))) := by
    have hbody :
        Formula.subst (Subst.single (hospTerm (ctx := []) .hospB))
          (Formula.subst (Subst.lift HospitalSort.principal (Subst.single (peterTerm (ctx := []))))
            (Formula.subst (Subst.lift HospitalSort.principal (Subst.lift HospitalSort.patient
              (Subst.single (aliceTerm (ctx := [])))))
              (.imp (.and (.attest (hospTerm .hospA) (isHospitalF (.var .zero)))
                          (.attest (.var .zero)
                            (isPhysicianOfF (.var (.succ (.succ .zero))) (.var (.succ .zero)))))
                    (.attest (hospTerm .hospA)
                      (isPhysicianOfF (.var (.succ (.succ .zero))) (.var (.succ .zero))))))) =
        (.imp (.and (.attest (hospTerm .hospA) (isHospitalF (hospTerm .hospB)))
                   (.attest (hospTerm .hospB) (isPhysicianOfF aliceTerm peterTerm)))
             (.attest (hospTerm .hospA) (isPhysicianOfF aliceTerm peterTerm)) :
          Sentence hospitalSig) := by
      simp only [Formula.subst_imp, Formula.subst_and, Formula.subst_attest, subst_isHospitalF,
        subst_isPhysicianOfF]
      rfl
    exact hbody ▸ h3
  have hb3 : Deriv hospitalSig hospitalRepairedPolicies hospB3 :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  exact Deriv.mp hinst (Deriv.andR hospital_repaired_isHospitalB hb3)

/-- Repaired Figure 1 main query `?_0 : A ▷ readMedRec(Alice, Peter)` (`main.tex:622, 655-661`),
combining `a₂` (`isPhysicianOf(X, Y) ⇒ A ▷ readMedRec(X, Y)`) with `?_1` via lax bind. -/
theorem hospital_repaired_derivable :
    Deriv hospitalSig hospitalRepairedPolicies
      (.attest (hospTerm .hospA) (readMedRecF aliceTerm peterTerm)) := by
  have ha2 : Deriv hospitalSig hospitalRepairedPolicies hospA2 :=
    Deriv.id _ (by simp [hospitalRepairedPolicies])
  have h1 := Deriv.allE aliceTerm ha2
  have h2 := Deriv.allE peterTerm h1
  have hinst : Deriv hospitalSig hospitalRepairedPolicies
      (.imp (isPhysicianOfF aliceTerm peterTerm)
            (.attest (hospTerm .hospA) (readMedRecF aliceTerm peterTerm))) := by
    have hbody :
        Formula.subst (Subst.single (peterTerm (ctx := [])))
          (Formula.subst (Subst.lift HospitalSort.patient (Subst.single (aliceTerm (ctx := []))))
            (.imp (isPhysicianOfF (.var (.succ .zero)) (.var .zero))
                  (.attest (hospTerm .hospA) (readMedRecF (.var (.succ .zero)) (.var .zero))))) =
        (.imp (isPhysicianOfF aliceTerm peterTerm)
             (.attest (hospTerm .hospA) (readMedRecF aliceTerm peterTerm)) :
          Sentence hospitalSig) := by
      simp only [Formula.subst_imp, Formula.subst_attest, subst_isPhysicianOfF, subst_readMedRecF]
      rfl
    exact hbody ▸ h2
  have hbind := @attest_bind hospitalSig [] (hospTerm .hospA) (isPhysicianOfF aliceTerm peterTerm)
    (readMedRecF aliceTerm peterTerm)
  exact Deriv.mp (Deriv.mp (hbind.weaken (fun _ h ↦ absurd h List.not_mem_nil)) hinst)
    hospital_repaired_isPhysicianOf

/-! ### Chapter 3 Figure 2: CA and HMO Delegation (`main.tex:666-678, 729`) -/

/-- Policy `ca₁ : ∀ x, DL[CA → HMO] isHospital(x)` (`main.tex:669`). -/
@[expose]
def hospCA1 : Sentence hospitalSig :=
  .all .principal (delegate (hospTerm .ca) (hospTerm .hmo) (isHospitalF (.var .zero)))

/-- Policy `hmo₁ : ∀ K x, (K = A ∨ (K = B ∨ K = C)) ⇒ (K ▷ isHospital(x)) ⇒ HMO ▷ isHospital(x)`
(`main.tex:673-674`). -/
@[expose]
def hospHMO1 : Sentence hospitalSig :=
  .all .principal (.all .principal
    (.imp (.or (eqHospF (.var (.succ .zero)) (hospTerm .hospA))
               (.or (eqHospF (.var (.succ .zero)) (hospTerm .hospB))
                    (eqHospF (.var (.succ .zero)) (hospTerm .hospC))))
          (.imp (.attest (.var (.succ .zero)) (isHospitalF (.var .zero)))
                (.attest (hospTerm .hmo) (isHospitalF (.var .zero))))))

/-- Figure 2 HMO rule soundness (`main.tex:673-674`): if `K ∈ {A, B, C}` and `K ▷ isHospital(x)`,
then `HMO ▷ isHospital(x)`. -/
theorem hmo_derives_isHospital {Γ : List (Sentence hospitalSig)}
    (K x : Term hospitalSig [] .principal)
    (hhmo : Deriv hospitalSig Γ hospHMO1)
    (hmem : Deriv hospitalSig Γ (.or (eqHospF K (hospTerm .hospA))
      (.or (eqHospF K (hospTerm .hospB)) (eqHospF K (hospTerm .hospC)))))
    (hk : Deriv hospitalSig Γ (.attest K (isHospitalF x))) :
    Deriv hospitalSig Γ (.attest (hospTerm .hmo) (isHospitalF x)) := by
  have h1 := Deriv.allE K hhmo
  have h2 := Deriv.allE x h1
  have hbody :
      Formula.subst (Subst.single x)
        (Formula.subst (Subst.lift HospitalSort.principal (Subst.single K))
          (.imp (.or (eqHospF (.var (.succ .zero)) (hospTerm .hospA))
                     (.or (eqHospF (.var (.succ .zero)) (hospTerm .hospB))
                          (eqHospF (.var (.succ .zero)) (hospTerm .hospC))))
                (.imp (.attest (.var (.succ .zero)) (isHospitalF (.var .zero)))
                      (.attest (hospTerm .hmo) (isHospitalF (.var .zero)))))) =
      .imp (.or (eqHospF K (hospTerm .hospA))
                (.or (eqHospF K (hospTerm .hospB)) (eqHospF K (hospTerm .hospC))))
           (.imp (.attest K (isHospitalF x))
                 (.attest (hospTerm .hmo) (isHospitalF x))) := by
    have hK : Term.subst (Subst.single x) (Term.shift HospitalSort.principal K) = K :=
      Term.subst0_shift K x
    simp only [Formula.subst_imp, Formula.subst_or, Formula.subst_attest, subst_eqHospF,
      subst_isHospitalF]
    have hK' : Term.subst (Subst.single x)
        (Term.subst (Subst.lift HospitalSort.principal (Subst.single K))
          (Term.var (Var.succ Var.zero))) = K := hK
    rw [hK']
    rfl
  exact Deriv.mp (Deriv.mp (hbody ▸ h2) hmem) hk

/-- Figure 2 CA delegation soundness (`main.tex:669-675, 729`): from `ca₁`, `hmo₁`,
`K ∈ {A, B, C}`, and `K ▷ isHospital(x)`, derive `CA ▷ isHospital(x)`. -/
theorem ca_derives_isHospital {Γ : List (Sentence hospitalSig)}
    (K x : Term hospitalSig [] .principal)
    (hca : Deriv hospitalSig Γ hospCA1)
    (hhmo : Deriv hospitalSig Γ hospHMO1)
    (hmem : Deriv hospitalSig Γ (.or (eqHospF K (hospTerm .hospA))
      (.or (eqHospF K (hospTerm .hospB)) (eqHospF K (hospTerm .hospC)))))
    (hk : Deriv hospitalSig Γ (.attest K (isHospitalF x))) :
    Deriv hospitalSig Γ (.attest (hospTerm .ca) (isHospitalF x)) := by
  have hdel : Deriv hospitalSig Γ (delegate (hospTerm .ca) (hospTerm .hmo) (isHospitalF x)) := by
    have hinst := Deriv.allE x hca
    have hbody :
        Formula.subst (Subst.single x)
          (delegate (hospTerm .ca) (hospTerm .hmo) (isHospitalF (.var .zero))) =
        delegate (hospTerm .ca) (hospTerm .hmo) (isHospitalF x) :=
      rfl
    exact hbody ▸ hinst
  exact delegate_sound hdel (hmo_derives_isHospital K x hhmo hmem hk)

/-- Top-level CA authority derivation (`main.tex:719-729`): adding `authority CA (isHospital x)`
yields unconditional validity `isHospital(x)`. -/
theorem ca_authority_isHospital {Γ : List (Sentence hospitalSig)}
    (K x : Term hospitalSig [] .principal)
    (hauth : Deriv hospitalSig Γ (authority (hospTerm .ca) (isHospitalF x)))
    (hca : Deriv hospitalSig Γ hospCA1)
    (hhmo : Deriv hospitalSig Γ hospHMO1)
    (hmem : Deriv hospitalSig Γ (.or (eqHospF K (hospTerm .hospA))
      (.or (eqHospF K (hospTerm .hospB)) (eqHospF K (hospTerm .hospC)))))
    (hk : Deriv hospitalSig Γ (.attest K (isHospitalF x))) :
    Deriv hospitalSig Γ (isHospitalF x) :=
  authority_sound hauth (ca_derives_isHospital K x hca hhmo hmem hk)

/-! ### Chapter 5: Needham–Schroeder Protocol & Epistemic Secrecy (`main.tex:889-954`) -/

/-- Sorts for the Chapter 5 Needham–Schroeder signature (`Principal` and `Nonce`). -/
inductive NSPSort : Type where
  /-- Principal sort. -/
  | principal : NSPSort
  /-- Nonce sort. -/
  | nonce : NSPSort
  deriving DecidableEq

/-- Arity profile `(Principal, Nonce)` for `msg₁(A, N_a)`. -/
@[expose]
def msg1Profile : Fin 2 → NSPSort
  | ⟨0, _⟩ => .principal
  | ⟨1, _⟩ => .nonce

/-- Arity profile `(Principal, Nonce, Nonce)` for `msg₂(B, N_a, N_b)`. -/
@[expose]
def msg2Profile : Fin 3 → NSPSort
  | ⟨0, _⟩ => .principal
  | ⟨1, _⟩ => .nonce
  | ⟨2, _⟩ => .nonce

/-- Relation symbols for the Chapter 5 Needham–Schroeder signature (`main.tex:908-944`). -/
inductive NSPRel : (n : ℕ) → (Fin n → NSPSort) → Type where
  /-- Protocol message 1: `msg₁(A, x_a)`. -/
  | msg1 : NSPRel 2 msg1Profile
  /-- Protocol message 2: `msg₂(B, x_a, x_b)`. -/
  | msg2 : NSPRel 3 msg2Profile
  /-- Protocol message 3: `msg₃(x_b)`. -/
  | msg3 : NSPRel 1 (fun _ ↦ .nonce)
  /-- Unary secret-nonce predicate `nonce(N)` (`main.tex:941`). -/
  | noncePred : NSPRel 1 (fun _ ↦ .nonce)
  /-- Principal equality `K = L` (`main.tex:942`). -/
  | eqPrinc : NSPRel 2 (fun _ ↦ .principal)

/-- Multi-sorted Needham–Schroeder signature parameterized by principal constants `P` and
nonce constants `N`. -/
abbrev nspSig (P N : Type) : Signature.{0} where
  SortId := NSPSort
  principalSort := NSPSort.principal
  Const
    | .principal => P
    | .nonce => N
  Func _ _ _ := PEmpty
  Rel := NSPRel

/-- Argument tuple for `msg₁(p, n)`. -/
@[expose]
def msg1Args {P N : Type} {ctx : List NSPSort}
    (p : PrincipalTerm (nspSig P N) ctx) (n : Term (nspSig P N) ctx .nonce) :
    (i : Fin 2) → Term (nspSig P N) ctx (msg1Profile i)
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => n

/-- Argument tuple for `msg₂(p, n₁, n₂)`. -/
@[expose]
def msg2Args {P N : Type} {ctx : List NSPSort}
    (p : PrincipalTerm (nspSig P N) ctx) (n₁ n₂ : Term (nspSig P N) ctx .nonce) :
    (i : Fin 3) → Term (nspSig P N) ctx (msg2Profile i)
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => n₁
  | ⟨2, _⟩ => n₂

/-- Argument tuple for binary principal equality `p₁ = p₂`. -/
@[expose]
def pairPrincArgs {P N : Type} {ctx : List NSPSort}
    (p₁ p₂ : PrincipalTerm (nspSig P N) ctx) : Fin 2 → PrincipalTerm (nspSig P N) ctx
  | ⟨0, _⟩ => p₁
  | ⟨1, _⟩ => p₂

/-- Principal constant term in `nspSig P N`. -/
@[expose]
def nspPrinc {P N : Type} {ctx : List NSPSort} (K : P) : PrincipalTerm (nspSig P N) ctx :=
  @Term.const (nspSig P N) ctx NSPSort.principal K

/-- Nonce constant term in `nspSig P N`. -/
@[expose]
def nspNonce {P N : Type} {ctx : List NSPSort} (n : N) : Term (nspSig P N) ctx .nonce :=
  @Term.const (nspSig P N) ctx NSPSort.nonce n

/-- Hereditary Harrop program `NSP(A, B)` (`main.tex:908-910`):
`(∀ x_a : Nonce) ((∀ x_b : Nonce), B ▷ msg₃(x_b) ⇒ A ▷ msg₂(B, x_a, x_b)) ⇒ B ▷ msg₁(A, x_a)`. -/
@[expose]
def nspProgram {P N : Type} (A B : P) : DFormula (nspSig P N) [] :=
  .all .nonce
    (.imp
      (.all .nonce
        (.imp (.atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)))
              (.atom (.attest (nspPrinc A) NSPRel.msg2
                (msg2Args (nspPrinc B) (.var (.succ .zero)) (.var .zero))))))
      (.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc A) (.var .zero))))

/-- Initiator `A`'s continuation clause `h_a` (`main.tex:915`):
`(∀ x_b : Nonce), B ▷ msg₃(x_b) ⇒ A ▷ msg₂(B, N_a, x_b)`. -/
@[expose]
def nspHa {P N : Type} (A B : P) (na : N) : DFormula (nspSig P N) [] :=
  .all .nonce
    (.imp (.atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)))
          (.attest (nspPrinc A) NSPRel.msg2
            (msg2Args (nspPrinc B) (nspNonce na) (.var .zero))))

private theorem nsp_subst_msg1 {P N : Type} {ctx ctx' : List NSPSort}
    (σ : Subst (nspSig P N) ctx ctx')
    (k p : PrincipalTerm (nspSig P N) ctx) (n : Term (nspSig P N) ctx .nonce) :
    (HAtom.attest k NSPRel.msg1 (msg1Args p n)).subst σ =
      .attest (Term.subst σ k) NSPRel.msg1 (msg1Args (Term.subst σ p) (Term.subst σ n)) :=
  congrArg (HAtom.attest (sig := nspSig P N) (Term.subst σ k) NSPRel.msg1)
    (funext fun i ↦ by fin_cases i <;> rfl)

private theorem nsp_subst_msg2 {P N : Type} {ctx ctx' : List NSPSort}
    (σ : Subst (nspSig P N) ctx ctx')
    (k p : PrincipalTerm (nspSig P N) ctx) (n₁ n₂ : Term (nspSig P N) ctx .nonce) :
    (HAtom.attest k NSPRel.msg2 (msg2Args p n₁ n₂)).subst σ =
      .attest (Term.subst σ k) NSPRel.msg2
        (msg2Args (Term.subst σ p) (Term.subst σ n₁) (Term.subst σ n₂)) :=
  congrArg (HAtom.attest (sig := nspSig P N) (Term.subst σ k) NSPRel.msg2)
    (funext fun i ↦ by fin_cases i <;> rfl)

private theorem nsp_rename_msg2 {P N : Type} {ctx ctx' : List NSPSort}
    (ρ : Renaming ctx ctx')
    (k p : PrincipalTerm (nspSig P N) ctx) (n₁ n₂ : Term (nspSig P N) ctx .nonce) :
    (HAtom.attest k NSPRel.msg2 (msg2Args p n₁ n₂)).rename ρ =
      .attest (Term.rename ρ k) NSPRel.msg2
        (msg2Args (Term.rename ρ p) (Term.rename ρ n₁) (Term.rename ρ n₂)) := by
  rw [HAtom.rename_attest]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Five-step uniform proof executing one round of Needham–Schroeder (`main.tex:913-933`):
1. `B` backchains on `NSP(A, B)` instantiated at `N_a`;
2. `allR` introduces fresh nonce `x_b`;
3. `impR` adds `h_b : B ▷ msg₃(x_b)` to context;
4. `A` backchains on `h_a` instantiated at `x_b`;
5. `B` solves `B ▷ msg₃(x_b)` directly by `h_b`. -/
theorem nsp_uniform_proof {P N : Type} (A B : P) (na : N) :
    UniformProof (nspSig P N) [nspProgram A B, nspHa A B na]
      (.atom (.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc A) (nspNonce na)))) := by
  refine .backchain List.mem_cons_self (.allL (nspNonce na) ?_)
  have hsub1 :
      DFormula.subst0
        (.imp
          (.all NSPSort.nonce
            (.imp (.atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)))
                  (.atom (.attest (nspPrinc A) NSPRel.msg2
                    (msg2Args (nspPrinc B) (.var (.succ .zero)) (.var .zero))))))
          (.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc A) (.var .zero))))
        (nspNonce (ctx := []) na) =
      (.imp
        (.all NSPSort.nonce
          (.imp (.atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)))
                (.atom (.attest (nspPrinc A) NSPRel.msg2
                  (msg2Args (nspPrinc B) (nspNonce na) (.var .zero))))))
        (.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc A) (nspNonce na))) :
        DFormula (nspSig P N) []) := by
    change DFormula.imp
      (.all NSPSort.nonce
        (.imp (.atom ((HAtom.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)).subst _))
              (.atom ((HAtom.attest (nspPrinc A) NSPRel.msg2
                (msg2Args (nspPrinc B) (.var (.succ .zero)) (.var .zero))).subst _))))
      ((HAtom.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc A) (.var .zero))).subst _) = _
    rw [nsp_subst_msg2, nsp_subst_msg1]
    rfl
  refine hsub1.symm ▸ .impL (.allR (.impR ?_))
  refine .backchain
    (d := @DFormula.shift (nspSig P N) [] NSPSort.nonce (nspHa A B na))
    (by simp) (.allL (.var .zero) ?_)
  have hsub2 :
      DFormula.subst0
        (DFormula.rename (Renaming.lift NSPSort.nonce (Renaming.shift NSPSort.nonce))
          (.imp (.atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)))
                (.attest (nspPrinc A) NSPRel.msg2
                  (msg2Args (nspPrinc B) (nspNonce na) (.var .zero)))))
        (.var .zero) =
      (.imp (.atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)))
           (.attest (nspPrinc A) NSPRel.msg2
             (msg2Args (nspPrinc B) (nspNonce na) (.var .zero))) :
        DFormula (nspSig P N) [NSPSort.nonce]) := by
    change DFormula.imp
      (.atom (((HAtom.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ .var .zero)).rename _).subst _))
      (((HAtom.attest (nspPrinc A) NSPRel.msg2
        (msg2Args (nspPrinc B) (nspNonce na) (.var .zero))).rename _).subst _) = _
    rw [nsp_rename_msg2, nsp_subst_msg2]
    rfl
  exact hsub2.symm ▸ .impL (.backchain List.mem_cons_self (.init _))

/-- Cyberlogic soundness corollary of the Needham–Schroeder uniform proof (`main.tex:908-936`). -/
theorem nsp_derivable {P N : Type} (A B : P) (na : N) :
    Deriv (nspSig P N) [(nspProgram A B).toFormula, (nspHa A B na).toFormula]
      (.attest (nspPrinc B) (.rel NSPRel.msg1 (msg1Args (nspPrinc A) (nspNonce na)))) :=
  (nsp_uniform_proof A B na).toDeriv

/-- Textbook Needham–Schroeder plaintext protocol messages (`main.tex:895-897, 933`). -/
inductive NSPMessage (P N : Type) : Type where
  /-- Message 1 (`A → B : {A, N_a}_{Pub(B)}`). -/
  | msg1 (sender : P) (na : N) : NSPMessage P N
  /-- Message 2 (`B → A : {B, N_a, N_b}_{Pub(A)}`). -/
  | msg2 (responder : P) (na nb : N) : NSPMessage P N
  /-- Message 3 (`A → B : {N_b}_{Pub(B)}`). -/
  | msg3 (nb : N) : NSPMessage P N
  deriving DecidableEq

/-- Plaintext message trace corresponding to the three subqueries `?_0, ?_1, ?_2` exchanged
between `A` and `B` during `nsp_uniform_proof` (`main.tex:895-897, 916, 921, 928, 933`). -/
@[expose]
def nspRoundMessages {P N : Type} (A B : P) (na nb : N) : List (NSPMessage P N) :=
  [.msg1 A na, .msg2 B na nb, .msg3 nb]

/-- Each subquery formula `?_0, ?_1, ?_2` in `nsp_uniform_proof` corresponds 1:1 to a message in
`nspRoundMessages A B na nb` (`main.tex:933`). -/
@[expose]
def nspMessageGoal {P N : Type} (A B : P) : NSPMessage P N → GFormula (nspSig P N) []
  | .msg1 sender na => .atom (.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc sender)
      (nspNonce na)))
  | .msg2 responder na nb => .atom (.attest (nspPrinc A) NSPRel.msg2
      (msg2Args (nspPrinc responder) (nspNonce na) (nspNonce nb)))
  | .msg3 nb => .atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ nspNonce nb))

/-- The three textbook Needham–Schroeder messages map in exact order to the three subqueries
`?_0 = B ▷ msg₁(A, N_a)`, `?_1 = A ▷ msg₂(B, N_a, N_b)`, `?_2 = B ▷ msg₃(N_b)`. -/
theorem nspRoundMessages_goals {P N : Type} (A B : P) (na nb : N) :
    (nspRoundMessages A B na nb).map (nspMessageGoal A B) =
      [.atom (.attest (nspPrinc B) NSPRel.msg1 (msg1Args (nspPrinc A) (nspNonce na))),
       .atom (.attest (nspPrinc A) NSPRel.msg2
         (msg2Args (nspPrinc B) (nspNonce na) (nspNonce nb))),
       .atom (.attest (nspPrinc B) NSPRel.msg3 (fun _ ↦ nspNonce nb))] :=
  rfl

/-- Epistemic secrecy specification for Needham–Schroeder (`main.tex:940-944`):
`NSP(A, B) ⇒ (∃ N : Nonce), KB_{A}(nonce(N)) ∧ KB_{B}(nonce(N)) ∧
(∀ K : Principal), (K ≠ A ∧ K ≠ B) ⇒ ¬ KB_{K}(nonce(N))`. -/
@[expose]
def nspSecrecySpec {P N : Type} (A B : P) : Sentence (nspSig P N) :=
  .imp (nspProgram A B).toFormula
    (.ex .nonce
      (.and (.know {nspPrinc A} (.rel NSPRel.noncePred (fun _ ↦ .var .zero)))
        (.and (.know {nspPrinc B} (.rel NSPRel.noncePred (fun _ ↦ .var .zero)))
              (.all .principal
                (.imp (.and (Formula.neg (.rel NSPRel.eqPrinc
                              (pairPrincArgs (.var .zero) (nspPrinc A))))
                            (Formula.neg (.rel NSPRel.eqPrinc
                              (pairPrincArgs (.var .zero) (nspPrinc B)))))
                      (Formula.neg (.know {.var .zero}
                        (.rel NSPRel.noncePred (fun _ ↦ .var (.succ .zero))))))))))

/-- Non-entailment of secrecy (`main.tex:938`): the protocol specification `NSP(A, B)` alone does
not logically entail the secrecy property `nspSecrecySpec A B` in Cyberlogic. -/
theorem nsp_not_entails_secrecy {P N : Type} (A B : P) :
    ¬ Deriv (nspSig P N) ([] : List (Sentence (nspSig P N))) (nspSecrecySpec A B) := by
  intro hd
  let M : KripkeModel.{0, 0} (nspSig P N) := {
    World := Unit
    le := fun _ _ ↦ True
    le_refl := fun _ ↦ trivial
    le_trans := fun _ _ ↦ trivial
    Dom := fun s ↦ match s with | .principal => P | .nonce => N
    ExistsAt := fun _ _ _ ↦ True
    existsAt_mono := fun _ _ ↦ trivial
    constInterp := fun {s} c ↦ match s, c with | .principal, p => p | .nonce, n => n
    const_existsAt := fun _ {_} _ ↦ trivial
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun _ {_ _} r ds ↦ match r with
      | .msg1 | .msg2 | .msg3 => True
      | .noncePred => False
      | .eqPrinc => ds 0 = ds 1
    rel_mono := fun _ _ _ h ↦ h
    attestWorlds := fun _ ↦ Set.univ
    knowRel := fun _ _ _ ↦ True
    knowRel_of_le := fun _ ↦ trivial
    knowRel_trans := fun _ _ ↦ trivial
    knowRel_anti := fun _ h ↦ h
    existsAt_of_knowRel := fun _ _ ↦ trivial
  }
  have hval := M.soundness hd () M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hprog : M.Sat () M.envNil (nspProgram A B).toFormula := by
    intro _ _ _ _ _ _ _ _ _ _
    trivial
  rcases hval () trivial hprog with ⟨_, _, hA, _⟩
  exact hA () trivial

/-- Epistemic secrecy from an inductive secrecy invariant (`main.tex:946`): in any Kripke model
with faithful principal equality, if a trace invariant ensures a nonce `n₀` exists at world `w`
such that `A` and `B` both know `nonce(n₀)` while every third party `K ∉ {A, B}` has an epistemic
alternative where `nonce(n₀)` fails, then `nspSecrecySpec A B` holds at `w`. -/
theorem nsp_secrecy_of_invariant {P N : Type} (A B : P)
    (M : KripkeModel.{0, 0} (nspSig P N))
    (heq : ∀ w (ds : Fin 2 → M.Dom .principal),
      M.relInterp w NSPRel.eqPrinc ds ↔ ds 0 = ds 1)
    (w : M.World)
    (n₀ : M.Dom .nonce) (hn₀ : M.ExistsAt w .nonce n₀)
    (hKnowA : ∀ v, M.knowRel {M.constInterp (s := NSPSort.principal) A} w v →
      M.relInterp v NSPRel.noncePred (fun _ ↦ n₀))
    (hKnowB : ∀ v, M.knowRel {M.constInterp (s := NSPSort.principal) B} w v →
      M.relInterp v NSPRel.noncePred (fun _ ↦ n₀))
    (hSecrecyInv : ∀ u, M.le w u → ∀ (K : M.Dom .principal), M.ExistsAt u .principal K →
      K ≠ M.constInterp (s := NSPSort.principal) A →
      K ≠ M.constInterp (s := NSPSort.principal) B →
      ∃ v, M.knowRel {K} u v ∧ ¬ M.relInterp v NSPRel.noncePred (fun _ ↦ n₀)) :
    M.Sat w M.envNil (nspSecrecySpec A B) := by
  intro u hwu _
  refine ⟨n₀, M.existsAt_mono hwu hn₀, ?_, ?_, ?_⟩
  · intro v hv
    have hImg : M.evalTerm (M.envCons n₀ M.envNil) '' {nspPrinc A} =
        {M.constInterp (s := NSPSort.principal) A} := by
      ext x; constructor
      · rintro ⟨_, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨nspPrinc A, rfl, rfl⟩
    rw [hImg] at hv
    exact hKnowA v (M.knowRel_trans (M.knowRel_of_le hwu) hv)
  · intro v hv
    have hImg : M.evalTerm (M.envCons n₀ M.envNil) '' {nspPrinc B} =
        {M.constInterp (s := NSPSort.principal) B} := by
      ext x; constructor
      · rintro ⟨_, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨nspPrinc B, rfl, rfl⟩
    rw [hImg] at hv
    exact hKnowB v (M.knowRel_trans (M.knowRel_of_le hwu) hv)
  · intro x hux K hK y hxy ⟨hneA, hneB⟩ z hyz hKnowK
    have hwz : M.le w z := M.le_trans hwu (M.le_trans hux (M.le_trans hxy hyz))
    have hKA : K ≠ M.constInterp (s := NSPSort.principal) A := fun h ↦
      hneA y (M.le_refl y) ((heq y _).mpr h)
    have hKB : K ≠ M.constInterp (s := NSPSort.principal) B := fun h ↦
      hneB y (M.le_refl y) ((heq y _).mpr h)
    have hKz : M.ExistsAt z .principal K := M.existsAt_mono (M.le_trans hxy hyz) hK
    rcases hSecrecyInv z hwz K hKz hKA hKB with ⟨v, hzv, hnot⟩
    have hzv' : M.knowRel
        (M.evalTerm (M.envCons (s := (nspSig P N).principalSort) K
          (M.envCons (s := NSPSort.nonce) n₀ M.envNil)) ''
          {Term.var (s := (nspSig P N).principalSort) Var.zero}) z v := by
      have hImg : M.evalTerm (M.envCons (s := (nspSig P N).principalSort) K
          (M.envCons (s := NSPSort.nonce) n₀ M.envNil)) ''
          {Term.var (s := (nspSig P N).principalSort) Var.zero} = {K} := by
        ext q; constructor
        · rintro ⟨_, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨Term.var Var.zero, rfl, rfl⟩
      rwa [hImg]
    exact hnot (hKnowK v hzv')

end Papers.arxiv_2304_00060
