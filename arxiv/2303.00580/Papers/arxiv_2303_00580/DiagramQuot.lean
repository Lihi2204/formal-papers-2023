module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.StringDiagrams

/-!
# Quotient PROP `DiagramQuot` and Cartesian Universal Property

This module constructs the quotient PROP `DiagramQuot n m = Quot (@DiagramEq n m)` of
`FinProbVect` string diagrams (`main.tex:316`), strictifies wire-count casts into a cast-free
calculus `HomQ`, and proves Fox's finite Cartesian product universal property (`qpair_leftProj`,
`qpair_rightProj`, `qpair_eta`, `qpair_ext`, `qprojWire_ext`, `qpair_swap`, `qpair_assoc`).

## Main definitions

* `Papers.arxiv_2303_00580.DiagramQuot`: quotient `Quot (@DiagramEq n m)`.
* `DiagramQuot.comp`, `DiagramQuot.tensor`, `DiagramQuot.evalFun`: lifted PROP operations.
* `Papers.arxiv_2303_00580.qpair`: universal pairing morphism `dupN k ≫ (f ⊗ g)`.

## Main results

* `qcomp_eraseN`, `qcomp_dupN`: naturality of multi-wire erasure `eraseN` and duplication `dupN`.
* `qpair_leftProj`, `qpair_rightProj`, `qpair_eta`, `qpair_ext`, `qprojWire_ext`:
  finite Cartesian product universal property and coordinatewise extensionality in `DiagramQuot`.
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Quotient PROP `DiagramQuot` and Basic Structural Laws -/

/-- Quotient of `Diagram n m` by the finite PROP presentation `DiagramEq`. -/
@[expose] def DiagramQuot (n m : ℕ) : Type := Quot (@DiagramEq n m)

theorem DiagramQuot.eq_of_eqv {n m : ℕ} {d₁ d₂ : Diagram n m} (h : DiagramEq d₁ d₂) :
    (Quot.mk _ d₁ : DiagramQuot n m) = Quot.mk _ d₂ :=
  Quot.sound h

theorem DiagramQuot.eqv_of_eq {n m : ℕ} {d₁ d₂ : Diagram n m}
    (h : (Quot.mk _ d₁ : DiagramQuot n m) = Quot.mk _ d₂) : DiagramEq d₁ d₂ := by
  let P : DiagramQuot n m → Prop :=
    Quot.lift (fun d ↦ DiagramEq d₁ d) fun _ _ hab ↦
      propext ⟨fun h₁ ↦ h₁.trans hab, fun h₁ ↦ h₁.trans hab.symm⟩
  exact Eq.mp (congrArg P h) (DiagramEq.refl d₁)

/-- Semantic evaluation lifted to `DiagramQuot n m`. -/
@[expose] def DiagramQuot.evalFun {n m : ℕ} : DiagramQuot n m → BitString n → BitString m :=
  Quot.lift Diagram.evalFun fun _ _ h ↦ by
    have he := diagramEq_sound h
    have hf := congrArg FinProbVect.Hom.toFun he
    simpa only [Diagram.eval_toFun] using hf

/-- Composition on `DiagramQuot`. -/
@[expose] def DiagramQuot.comp {n m k : ℕ} : DiagramQuot n m → DiagramQuot m k → DiagramQuot n k :=
  Quot.lift₂ (fun d₁ d₂ ↦ Quot.mk _ (d₁.comp d₂))
    (fun _ _ _ h ↦ Quot.sound (DiagramEq.comp_congr (DiagramEq.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (DiagramEq.comp_congr h (DiagramEq.refl _)))

/-- Tensor product on `DiagramQuot`. -/
@[expose] def DiagramQuot.tensor {n₁ m₁ n₂ m₂ : ℕ} :
    DiagramQuot n₁ m₁ → DiagramQuot n₂ m₂ → DiagramQuot (n₁ + n₂) (m₁ + m₂) :=
  Quot.lift₂ (fun d₁ d₂ ↦ Quot.mk _ (d₁.tensor d₂))
    (fun _ _ _ h ↦ Quot.sound (DiagramEq.tensor_congr (DiagramEq.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (DiagramEq.tensor_congr h (DiagramEq.refl _)))

/-- Quotient class of a syntactic `Diagram n m` in `DiagramQuot n m`. -/
abbrev qmk {n m : ℕ} (d : Diagram n m) : DiagramQuot n m := Quot.mk _ d

theorem DiagramQuot.ind {n m : ℕ} {motive : DiagramQuot n m → Prop}
    (h : ∀ d : Diagram n m, motive (qmk d)) (q : DiagramQuot n m) : motive q :=
  Quot.ind h q

/-- Quotient class of a wire-count cast morphism `Diagram.cast h`. -/
abbrev qcast {n m : ℕ} (h : n = m) : DiagramQuot n m := qmk (Diagram.cast h)

theorem qmk_comp {n m k : ℕ} (d₁ : Diagram n m) (d₂ : Diagram m k) :
    qmk (d₁.comp d₂) = (qmk d₁).comp (qmk d₂) := by
  rfl

theorem qmk_tensor {n₁ m₁ n₂ m₂ : ℕ} (d₁ : Diagram n₁ m₁) (d₂ : Diagram n₂ m₂) :
    qmk (d₁.tensor d₂) = (qmk d₁).tensor (qmk d₂) := by
  rfl

theorem qcomp_id {n m : ℕ} (f : DiagramQuot n m) :
    f.comp (qmk (Diagram.id m)) = f := by
  induction f using Quot.ind with
  | _ d => exact Quot.sound (DiagramEq.comp_id d)

theorem qid_comp {n m : ℕ} (f : DiagramQuot n m) :
    (qmk (Diagram.id n)).comp f = f := by
  induction f using Quot.ind with
  | _ d => exact Quot.sound (DiagramEq.id_comp d)

theorem qcomp_assoc {n m k l : ℕ} (f : DiagramQuot n m) (g : DiagramQuot m k)
    (h : DiagramQuot k l) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  induction f using Quot.ind with
  | _ d₁ =>
    induction g using Quot.ind with
    | _ d₂ =>
      induction h using Quot.ind with
      | _ d₃ => exact Quot.sound (DiagramEq.assoc d₁ d₂ d₃)

theorem qid_tensor_id (n m : ℕ) :
    (qmk (Diagram.id n)).tensor (qmk (Diagram.id m)) = qmk (Diagram.id (n + m)) :=
  Quot.sound (DiagramEq.id_tensor_id n m)

theorem qtensor_comp {n₁ m₁ k₁ n₂ m₂ k₂ : ℕ}
    (f₁ : DiagramQuot n₁ m₁) (g₁ : DiagramQuot m₁ k₁)
    (f₂ : DiagramQuot n₂ m₂) (g₂ : DiagramQuot m₂ k₂) :
    (f₁.tensor f₂).comp (g₁.tensor g₂) = (f₁.comp g₁).tensor (f₂.comp g₂) := by
  induction f₁ using Quot.ind with
  | _ a₁ =>
    induction g₁ using Quot.ind with
    | _ b₁ =>
      induction f₂ using Quot.ind with
      | _ a₂ =>
        induction g₂ using Quot.ind with
        | _ b₂ => exact Quot.sound (DiagramEq.tensor_comp a₁ b₁ a₂ b₂)

theorem qcast_rfl (n : ℕ) :
    qcast (rfl : n = n) = qmk (Diagram.id n) :=
  Quot.sound (DiagramEq.cast_rfl n)

theorem qcast_trans {n m k : ℕ} (h₁ : n = m) (h₂ : m = k) :
    (qcast h₁).comp (qcast h₂) = qcast (h₁.trans h₂) :=
  Quot.sound (DiagramEq.cast_trans h₁ h₂)

theorem qcast_tensor {n₁ m₁ n₂ m₂ : ℕ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) :
    (qcast h₁).tensor (qcast h₂) = qcast (congrArg₂ (· + ·) h₁ h₂) :=
  Quot.sound (DiagramEq.cast_tensor h₁ h₂)

theorem qcast_inv_right {n m : ℕ} (h : n = m) :
    (qcast h).comp (qcast h.symm) = qmk (Diagram.id n) := by
  rw [qcast_trans, qcast_rfl]

theorem qcast_inv_left {n m : ℕ} (h : n = m) :
    (qcast h.symm).comp (qcast h) = qmk (Diagram.id m) := by
  rw [qcast_trans, qcast_rfl]

theorem qtensor_assoc {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
    (f₁ : DiagramQuot n₁ m₁) (f₂ : DiagramQuot n₂ m₂) (f₃ : DiagramQuot n₃ m₃) :
    ((f₁.tensor f₂).tensor f₃).comp (qcast (Nat.add_assoc m₁ m₂ m₃)) =
      (qcast (Nat.add_assoc n₁ n₂ n₃)).comp (f₁.tensor (f₂.tensor f₃)) := by
  induction f₁ using Quot.ind with
  | _ d₁ =>
    induction f₂ using Quot.ind with
    | _ d₂ =>
      induction f₃ using Quot.ind with
      | _ d₃ => exact Quot.sound (DiagramEq.tensor_assoc d₁ d₂ d₃)

theorem qtensor_left_unit {n m : ℕ} (f : DiagramQuot n m) :
    ((qmk (Diagram.id 0)).tensor f).comp (qcast (Nat.zero_add m)) =
      (qcast (Nat.zero_add n)).comp f := by
  induction f using Quot.ind with
  | _ d => exact Quot.sound (DiagramEq.tensor_left_unit d)

theorem qtensor_right_unit {n m : ℕ} (f : DiagramQuot n m) :
    (f.tensor (qmk (Diagram.id 0))).comp (qcast (Nat.add_zero m)) =
      (qcast (Nat.add_zero n)).comp f := by
  induction f using Quot.ind with
  | _ d => exact Quot.sound (DiagramEq.tensor_right_unit d)

theorem qswap_swap (n m : ℕ) :
    (qmk (Diagram.swap n m)).comp (qmk (Diagram.swap m n)) = qmk (Diagram.id (n + m)) :=
  Quot.sound (DiagramEq.swap_swap n m)

theorem qswap_natural {n₁ m₁ n₂ m₂ : ℕ}
    (f₁ : DiagramQuot n₁ m₁) (f₂ : DiagramQuot n₂ m₂) :
    (f₁.tensor f₂).comp (qmk (Diagram.swap m₁ m₂)) =
      (qmk (Diagram.swap n₁ n₂)).comp (f₂.tensor f₁) := by
  induction f₁ using Quot.ind with
  | _ d₁ =>
    induction f₂ using Quot.ind with
    | _ d₂ => exact Quot.sound (DiagramEq.swap_natural d₁ d₂)

theorem qswap_assoc_left (a b c : ℕ) :
    qmk (Diagram.swap (a + b) c) =
      (qcast (Nat.add_assoc a b c)).comp
        (((qmk (Diagram.id a)).tensor (qmk (Diagram.swap b c))).comp
          ((qcast (Nat.add_assoc a c b).symm).comp
            (((qmk (Diagram.swap a c)).tensor (qmk (Diagram.id b))).comp
              (qcast (Nat.add_assoc c a b))))) :=
  Quot.sound (DiagramEq.swap_assoc_left a b c)

/-! ### Cast-Free Strictified PROP Calculus `HomQ` -/

/-- Packed morphism in `DiagramQuot` where wire-count `qcast`s become literal equalities. -/
private structure HomQ where
  dom : ℕ
  cod : ℕ
  val : DiagramQuot dom cod

private theorem HomQ.ext_heq {f g : HomQ} (hd : f.dom = g.dom) (hc : f.cod = g.cod)
    (hv : HEq f.val g.val) : f = g := by
  rcases f with ⟨d₁, c₁, v₁⟩
  rcases g with ⟨d₂, c₂, v₂⟩
  dsimp only at hd hc hv
  subst hd; subst hc
  cases eq_of_heq hv
  rfl

private def HomQ.of {n m : ℕ} (f : DiagramQuot n m) : HomQ := ⟨n, m, f⟩

private def HomQ.ofD {n m : ℕ} (d : Diagram n m) : HomQ := HomQ.of (qmk d)

private def HomQ.id (n : ℕ) : HomQ := HomQ.ofD (Diagram.id n)

private def HomQ.swap (n m : ℕ) : HomQ := HomQ.ofD (Diagram.swap n m)

private theorem HomQ.of_inj {n m : ℕ} {f g : DiagramQuot n m} (h : HomQ.of f = HomQ.of g) :
    f = g := by
  cases h
  rfl

private theorem HomQ.heq_of_qcast {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (f : DiagramQuot n₁ m₁) (g : DiagramQuot n₂ m₂)
    (h : (qcast hn.symm).comp (f.comp (qcast hm)) = g) : HEq f g := by
  subst hn; subst hm
  rw [qcast_rfl, qcast_rfl, qid_comp, qcomp_id] at h
  exact heq_of_eq h

private def HomQ.comp (f g : HomQ) : HomQ :=
  if h : f.cod = g.dom then ⟨f.dom, g.cod, f.val.comp ((qcast h).comp g.val)⟩ else f

private def HomQ.tensor (f g : HomQ) : HomQ :=
  ⟨f.dom + g.dom, f.cod + g.cod, f.val.tensor g.val⟩

local infixl:70 " ⊚ " => HomQ.comp
local infixl:75 " ⊠ " => HomQ.tensor

private theorem HomQ.comp_dom (f g : HomQ) : (f ⊚ g).dom = f.dom := by
  unfold HomQ.comp; split_ifs <;> rfl

private theorem HomQ.comp_cod {f g : HomQ} (h : f.cod = g.dom) : (f ⊚ g).cod = g.cod := by
  simp [HomQ.comp, h]

private theorem HomQ.of_comp {n m k : ℕ} (f : DiagramQuot n m) (g : DiagramQuot m k) :
    HomQ.of (f.comp g) = (HomQ.of f) ⊚ (HomQ.of g) := by
  simp only [HomQ.comp, HomQ.of, ↓reduceDIte, qcast_rfl, qid_comp]

private theorem HomQ.ofD_comp {n m k : ℕ} (d₁ : Diagram n m) (d₂ : Diagram m k) :
    HomQ.ofD (d₁.comp d₂) = (HomQ.ofD d₁) ⊚ (HomQ.ofD d₂) :=
  HomQ.of_comp (qmk d₁) (qmk d₂)

private theorem HomQ.of_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : DiagramQuot n₁ m₁) (g : DiagramQuot n₂ m₂) :
    HomQ.of (f.tensor g) = (HomQ.of f) ⊠ (HomQ.of g) :=
  rfl

private theorem HomQ.ofD_tensor {n₁ m₁ n₂ m₂ : ℕ} (d₁ : Diagram n₁ m₁) (d₂ : Diagram n₂ m₂) :
    HomQ.ofD (d₁.tensor d₂) = (HomQ.ofD d₁) ⊠ (HomQ.ofD d₂) :=
  rfl

private theorem HomQ.of_cast {n m : ℕ} (h : n = m) :
    HomQ.of (qcast h) = HomQ.id n := by
  subst h
  exact congrArg HomQ.of (qcast_rfl n)

private theorem HomQ.ofD_cast {n m : ℕ} (h : n = m) :
    HomQ.ofD (Diagram.cast h) = HomQ.id n :=
  HomQ.of_cast h

private theorem HomQ.id_comp {n : ℕ} {f : HomQ} (h : n = f.dom) :
    (HomQ.id n) ⊚ f = f := by
  rcases f with ⟨d, c, v⟩
  dsimp only at h
  subst h
  simp only [HomQ.comp, HomQ.id, HomQ.ofD, HomQ.of, ↓reduceDIte, qcast_rfl, qid_comp]

private theorem HomQ.comp_id {m : ℕ} {f : HomQ} (h : f.cod = m) :
    f ⊚ (HomQ.id m) = f := by
  rcases f with ⟨d, c, v⟩
  dsimp only at h
  subst h
  simp only [HomQ.comp, HomQ.id, HomQ.ofD, HomQ.of, ↓reduceDIte, qcast_rfl, qcomp_id]

private theorem HomQ.comp_assoc {f g h : HomQ} (h₁ : f.cod = g.dom) (h₂ : g.cod = h.dom) :
    (f ⊚ g) ⊚ h = f ⊚ (g ⊚ h) := by
  rcases f with ⟨df, cf, vf⟩
  rcases g with ⟨dg, cg, vg⟩
  rcases h with ⟨dh, ch, vh⟩
  dsimp only at h₁ h₂
  subst h₁; subst h₂
  have hL : (HomQ.mk df cf vf ⊚ HomQ.mk cf cg vg) ⊚ HomQ.mk cg ch vh =
      HomQ.mk df ch ((vf.comp vg).comp vh) := by
    have h1 : HomQ.mk df cf vf ⊚ HomQ.mk cf cg vg = HomQ.mk df cg (vf.comp vg) := by
      simp only [HomQ.comp, ↓reduceDIte, qcast_rfl, qid_comp]
    rw [h1]
    simp only [HomQ.comp, ↓reduceDIte, qcast_rfl, qid_comp]
  have hR : HomQ.mk df cf vf ⊚ (HomQ.mk cf cg vg ⊚ HomQ.mk cg ch vh) =
      HomQ.mk df ch (vf.comp (vg.comp vh)) := by
    have h2 : HomQ.mk cf cg vg ⊚ HomQ.mk cg ch vh = HomQ.mk cf ch (vg.comp vh) := by
      simp only [HomQ.comp, ↓reduceDIte, qcast_rfl, qid_comp]
    rw [h2]
    simp only [HomQ.comp, ↓reduceDIte, qcast_rfl, qid_comp]
  rw [hL, hR, qcomp_assoc]

private theorem HomQ.id_tensor_id (n m : ℕ) :
    (HomQ.id n) ⊠ (HomQ.id m) = HomQ.id (n + m) :=
  congrArg HomQ.of (qid_tensor_id n m)

private theorem HomQ.tensor_comp {f₁ g₁ f₂ g₂ : HomQ}
    (h₁ : f₁.cod = g₁.dom) (h₂ : f₂.cod = g₂.dom) :
    (f₁ ⊠ f₂) ⊚ (g₁ ⊠ g₂) = (f₁ ⊚ g₁) ⊠ (f₂ ⊚ g₂) := by
  rcases f₁ with ⟨df₁, cf₁, vf₁⟩
  rcases g₁ with ⟨dg₁, cg₁, vg₁⟩
  rcases f₂ with ⟨df₂, cf₂, vf₂⟩
  rcases g₂ with ⟨dg₂, cg₂, vg₂⟩
  dsimp only at h₁ h₂
  subst h₁; subst h₂
  have hL : (HomQ.mk df₁ cf₁ vf₁ ⊠ HomQ.mk df₂ cf₂ vf₂) ⊚
      (HomQ.mk cf₁ cg₁ vg₁ ⊠ HomQ.mk cf₂ cg₂ vg₂) =
      HomQ.mk (df₁ + df₂) (cg₁ + cg₂) ((vf₁.tensor vf₂).comp (vg₁.tensor vg₂)) := by
    simp only [HomQ.comp, HomQ.tensor, ↓reduceDIte, qcast_rfl, qid_comp]
  have hR1 : HomQ.mk df₁ cf₁ vf₁ ⊚ HomQ.mk cf₁ cg₁ vg₁ = HomQ.mk df₁ cg₁ (vf₁.comp vg₁) := by
    simp only [HomQ.comp, ↓reduceDIte, qcast_rfl, qid_comp]
  have hR2 : HomQ.mk df₂ cf₂ vf₂ ⊚ HomQ.mk cf₂ cg₂ vg₂ = HomQ.mk df₂ cg₂ (vf₂.comp vg₂) := by
    simp only [HomQ.comp, ↓reduceDIte, qcast_rfl, qid_comp]
  rw [hL, hR1, hR2, qtensor_comp]
  rfl

private theorem HomQ.tensor_assoc (f g h : HomQ) :
    (f ⊠ g) ⊠ h = f ⊠ (g ⊠ h) := by
  rcases f with ⟨df, cf, vf⟩
  rcases g with ⟨dg, cg, vg⟩
  rcases h with ⟨dh, ch, vh⟩
  refine HomQ.ext_heq (Nat.add_assoc df dg dh) (Nat.add_assoc cf cg ch) ?_
  refine HomQ.heq_of_qcast (Nat.add_assoc df dg dh) (Nat.add_assoc cf cg ch) _ _ ?_
  change (qcast (Nat.add_assoc df dg dh).symm).comp
      (((vf.tensor vg).tensor vh).comp (qcast (Nat.add_assoc cf cg ch))) =
    vf.tensor (vg.tensor vh)
  rw [qtensor_assoc, ← qcomp_assoc, qcast_inv_left, qid_comp]

private theorem HomQ.tensor_id_left (f : HomQ) :
    (HomQ.id 0) ⊠ f = f := by
  rcases f with ⟨df, cf, vf⟩
  refine HomQ.ext_heq (Nat.zero_add df) (Nat.zero_add cf) ?_
  refine HomQ.heq_of_qcast (Nat.zero_add df) (Nat.zero_add cf) _ _ ?_
  change (qcast (Nat.zero_add df).symm).comp
      (((qmk (Diagram.id 0)).tensor vf).comp (qcast (Nat.zero_add cf))) = vf
  rw [qtensor_left_unit, ← qcomp_assoc, qcast_inv_left, qid_comp]

private theorem HomQ.tensor_id_right (f : HomQ) :
    f ⊠ (HomQ.id 0) = f := by
  rcases f with ⟨df, cf, vf⟩
  refine HomQ.ext_heq (Nat.add_zero df) (Nat.add_zero cf) ?_
  refine HomQ.heq_of_qcast (Nat.add_zero df) (Nat.add_zero cf) _ _ ?_
  change (qcast (Nat.add_zero df).symm).comp
      ((vf.tensor (qmk (Diagram.id 0))).comp (qcast (Nat.add_zero cf))) = vf
  rw [qtensor_right_unit, ← qcomp_assoc, qcast_inv_left, qid_comp]

private theorem HomQ.swap_swap (n m : ℕ) :
    (HomQ.swap n m) ⊚ (HomQ.swap m n) = HomQ.id (n + m) := by
  rw [HomQ.swap, HomQ.swap, HomQ.ofD, HomQ.ofD, ← HomQ.of_comp, qswap_swap]
  rfl

private theorem HomQ.swap_zero_left (m : ℕ) : HomQ.swap 0 m = HomQ.id m := by
  have hs : qmk (Diagram.swap 0 m) = qcast (Nat.add_comm 0 m) :=
    Quot.sound (DiagramEq.swap_zero_left m)
  refine HomQ.ext_heq (Nat.zero_add m) (Nat.add_zero m) ?_
  refine HomQ.heq_of_qcast (Nat.zero_add m) (Nat.add_zero m) _ _ ?_
  change (qcast (Nat.zero_add m).symm).comp
      ((qmk (Diagram.swap 0 m)).comp (qcast (Nat.add_zero m))) = qmk (Diagram.id m)
  rw [hs, qcast_trans, qcast_trans, qcast_rfl]

private theorem HomQ.swap_zero_right (n : ℕ) : HomQ.swap n 0 = HomQ.id n := by
  have hs : qmk (Diagram.swap n 0) = qcast (Nat.add_comm n 0) :=
    Quot.sound (DiagramEq.swap_zero_right n)
  refine HomQ.ext_heq (Nat.add_zero n) (Nat.zero_add n) ?_
  refine HomQ.heq_of_qcast (Nat.add_zero n) (Nat.zero_add n) _ _ ?_
  change (qcast (Nat.add_zero n).symm).comp
      ((qmk (Diagram.swap n 0)).comp (qcast (Nat.zero_add n))) = qmk (Diagram.id n)
  rw [hs, qcast_trans, qcast_trans, qcast_rfl]

private theorem HomQ.swap_natural (f g : HomQ) :
    (f ⊠ g) ⊚ (HomQ.swap f.cod g.cod) = (HomQ.swap f.dom g.dom) ⊚ (g ⊠ f) := by
  rcases f with ⟨df, cf, vf⟩
  rcases g with ⟨dg, cg, vg⟩
  change (HomQ.of (vf.tensor vg)) ⊚ (HomQ.of (qmk (Diagram.swap cf cg))) =
    (HomQ.of (qmk (Diagram.swap df dg))) ⊚ (HomQ.of (vg.tensor vf))
  rw [← HomQ.of_comp, ← HomQ.of_comp, qswap_natural]

private theorem HomQ.swap_natural_eq (f g : HomQ) (df cf dg cg : ℕ)
    (hdf : f.dom = df := by rfl) (hcf : f.cod = cf := by rfl)
    (hdg : g.dom = dg := by rfl) (hcg : g.cod = cg := by rfl) :
    (f ⊠ g) ⊚ (HomQ.swap cf cg) = (HomQ.swap df dg) ⊚ (g ⊠ f) := by
  subst hdf hcf hdg hcg
  exact HomQ.swap_natural f g

private theorem HomQ.swap_assoc_left (a b c : ℕ) :
    HomQ.swap (a + b) c =
      ((HomQ.id a) ⊠ (HomQ.swap b c)) ⊚ ((HomQ.swap a c) ⊠ (HomQ.id b)) := by
  have hL := congrArg HomQ.of (qswap_assoc_left a b c)
  rw [HomQ.of_comp, HomQ.of_comp, HomQ.of_comp, HomQ.of_comp, HomQ.of_cast, HomQ.of_cast,
    HomQ.of_cast, HomQ.of_tensor, HomQ.of_tensor] at hL
  change HomQ.swap (a + b) c =
    (HomQ.id ((a + b) + c)) ⊚
      (((HomQ.id a) ⊠ (HomQ.swap b c)) ⊚
        ((HomQ.id (a + (c + b))) ⊚
          (((HomQ.swap a c) ⊠ (HomQ.id b)) ⊚ (HomQ.id ((c + a) + b))))) at hL
  have h1 : (((HomQ.swap a c) ⊠ (HomQ.id b)) ⊚ (HomQ.id ((c + a) + b))) =
      (HomQ.swap a c) ⊠ (HomQ.id b) := HomQ.comp_id rfl
  have h2 : (HomQ.id (a + (c + b))) ⊚ ((HomQ.swap a c) ⊠ (HomQ.id b)) =
      (HomQ.swap a c) ⊠ (HomQ.id b) :=
    HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)
  have h3 : (HomQ.id ((a + b) + c)) ⊚
      (((HomQ.id a) ⊠ (HomQ.swap b c)) ⊚ ((HomQ.swap a c) ⊠ (HomQ.id b))) =
      ((HomQ.id a) ⊠ (HomQ.swap b c)) ⊚ ((HomQ.swap a c) ⊠ (HomQ.id b)) :=
    HomQ.id_comp (by
      rw [HomQ.comp_dom]; dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)
  rw [h1, h2, h3] at hL
  exact hL

private theorem HomQ.swap_assoc_right (a b c : ℕ) :
    HomQ.swap a (b + c) =
      ((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a c)) := by
  have hc1 : ((HomQ.swap a b) ⊠ (HomQ.id c)).cod = ((HomQ.id b) ⊠ (HomQ.swap a c)).dom := by
    dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega
  have hc2 : (((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a c))).cod =
      (HomQ.swap (b + c) a).dom := by
    rw [HomQ.comp_cod hc1]; dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega
  have h1 :
      (((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a c))) ⊚
        (HomQ.swap (b + c) a) = HomQ.id (a + (b + c)) := by
    calc
      (((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a c))) ⊚
          (HomQ.swap (b + c) a)
        = ((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚
            (((HomQ.id b) ⊠ (HomQ.swap a c)) ⊚
              (((HomQ.id b) ⊠ (HomQ.swap c a)) ⊚ ((HomQ.swap b a) ⊠ (HomQ.id c)))) := by
          rw [HomQ.swap_assoc_left b c a,
            HomQ.comp_assoc hc1 (by
              rw [HomQ.comp_dom]
              dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of])]
      _ = ((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚
            ((((HomQ.id b) ⊠ (HomQ.swap a c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap c a))) ⊚
              ((HomQ.swap b a) ⊠ (HomQ.id c))) := by
          congr 1
          rw [← HomQ.comp_assoc (by rfl)
            (by dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)]
      _ = ((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.swap b a) ⊠ (HomQ.id c)) := by
          rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.swap_swap,
            HomQ.id_tensor_id,
            HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)]
      _ = HomQ.id ((a + b) + c) := by
          rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.swap_swap, HomQ.id_comp (by rfl),
            HomQ.id_tensor_id]
      _ = HomQ.id (a + (b + c)) := by congr 1; omega
  calc
    HomQ.swap a (b + c)
      = (HomQ.swap a (b + c)) ⊚ (HomQ.id ((b + c) + a)) := (HomQ.comp_id (by rfl)).symm
    _ = (HomQ.swap a (b + c)) ⊚ ((HomQ.swap (b + c) a) ⊚ (HomQ.swap a (b + c))) := by
        rw [HomQ.swap_swap]
    _ = ((HomQ.swap a (b + c)) ⊚ (HomQ.swap (b + c) a)) ⊚ (HomQ.swap a (b + c)) :=
        (HomQ.comp_assoc (by rfl) (by rfl)).symm
    _ = ((((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a c))) ⊚
          (HomQ.swap (b + c) a)) ⊚ (HomQ.swap a (b + c)) := by
        rw [HomQ.swap_swap, ← h1]
    _ = (((HomQ.swap a b) ⊠ (HomQ.id c)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a c))) ⊚
          ((HomQ.swap (b + c) a) ⊚ (HomQ.swap a (b + c))) :=
        HomQ.comp_assoc hc2 (by rfl)
    _ = _ := by
        rw [HomQ.swap_swap]
        exact HomQ.comp_id hc2

private theorem HomQ.ofD_dupN_succ (n : ℕ) :
    HomQ.ofD (Diagram.dupN (n + 1)) =
      ((HomQ.ofD (Diagram.dupN n)) ⊠ (HomQ.ofD Diagram.dup)) ⊚
        (HomQ.ofD (Diagram.middleSwap n n 1 1)) := by
  change HomQ.ofD (((Diagram.dupN n).tensor Diagram.dup).comp (Diagram.middleSwap n n 1 1)) = _
  rw [HomQ.ofD_comp, HomQ.ofD_tensor]

private theorem HomQ.ofD_middleSwap (a b c d : ℕ) :
    HomQ.ofD (Diagram.middleSwap a b c d) =
      (HomQ.id a) ⊠ ((HomQ.swap b c) ⊠ (HomQ.id d)) := by
  rw [Diagram.middleSwap_eq_comp]
  rw [HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_cast, HomQ.ofD_tensor,
    HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_cast, HomQ.ofD_tensor]
  change (HomQ.id ((a + b) + (c + d))) ⊚
    (((HomQ.id a) ⊠ ((HomQ.id (b + (c + d))) ⊚
      (((HomQ.swap b c) ⊠ (HomQ.id d)) ⊚ (HomQ.id ((c + b) + d))))) ⊚
      (HomQ.id (a + (c + (b + d))))) = _
  have h1 : (((HomQ.swap b c) ⊠ (HomQ.id d)) ⊚ (HomQ.id ((c + b) + d))) =
      (HomQ.swap b c) ⊠ (HomQ.id d) := HomQ.comp_id rfl
  have h2 : (HomQ.id (b + (c + d))) ⊚ ((HomQ.swap b c) ⊠ (HomQ.id d)) =
      (HomQ.swap b c) ⊠ (HomQ.id d) :=
    HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)
  have h3 : ((HomQ.id a) ⊠ ((HomQ.swap b c) ⊠ (HomQ.id d))) ⊚ (HomQ.id (a + (c + (b + d)))) =
      (HomQ.id a) ⊠ ((HomQ.swap b c) ⊠ (HomQ.id d)) :=
    HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)
  have h4 : (HomQ.id ((a + b) + (c + d))) ⊚ ((HomQ.id a) ⊠ ((HomQ.swap b c) ⊠ (HomQ.id d))) =
      (HomQ.id a) ⊠ ((HomQ.swap b c) ⊠ (HomQ.id d)) :=
    HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.swap, HomQ.id, HomQ.ofD, HomQ.of]; omega)
  rw [h1, h2, h3, h4]

private theorem HomQ.ofD_leftProj (a b : ℕ) :
    HomQ.ofD (Diagram.leftProj a b) = (HomQ.id a) ⊠ (HomQ.ofD (Diagram.eraseN b)) := by
  rw [Diagram.leftProj_eq_comp]
  rw [HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_tensor]
  exact HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of])

private theorem HomQ.ofD_rightProj (a b : ℕ) :
    HomQ.ofD (Diagram.rightProj a b) = (HomQ.ofD (Diagram.eraseN a)) ⊠ (HomQ.id b) := by
  rw [Diagram.rightProj_eq_comp]
  rw [HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_tensor]
  exact HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of])

private theorem HomQ.ofD_dup_erase_right :
    (HomQ.ofD Diagram.dup) ⊚ ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.erase)) = HomQ.id 1 := by
  have h : HomQ.ofD (Diagram.dup.comp (((Diagram.id 1).tensor Diagram.erase).comp
      (Diagram.cast (Nat.add_zero 1)))) = HomQ.ofD (Diagram.id 1) :=
    congrArg HomQ.of (Quot.sound DiagramEq.dup_erase_right)
  rw [HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_tensor] at h
  change (HomQ.ofD Diagram.dup) ⊚
      (((HomQ.id 1) ⊠ (HomQ.ofD Diagram.erase)) ⊚ (HomQ.id (1 + 0))) = HomQ.id 1 at h
  rw [HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of])] at h
  exact h

private theorem HomQ.ofD_dup_erase_left :
    (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.erase) ⊠ (HomQ.id 1)) = HomQ.id 1 := by
  have h : HomQ.ofD (Diagram.dup.comp ((Diagram.erase.tensor (Diagram.id 1)).comp
      (Diagram.cast (Nat.zero_add 1)))) = HomQ.ofD (Diagram.id 1) :=
    congrArg HomQ.of (Quot.sound DiagramEq.dup_erase_left)
  rw [HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_tensor] at h
  change (HomQ.ofD Diagram.dup) ⊚
      (((HomQ.ofD Diagram.erase) ⊠ (HomQ.id 1)) ⊚ (HomQ.id (0 + 1))) = HomQ.id 1 at h
  rw [HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of])] at h
  exact h

private theorem HomQ.ofD_dup_comm :
    (HomQ.ofD Diagram.dup) ⊚ (HomQ.swap 1 1) = HomQ.ofD Diagram.dup := by
  have h : HomQ.ofD (Diagram.dup.comp (Diagram.swap 1 1)) = HomQ.ofD Diagram.dup :=
    congrArg HomQ.of (Quot.sound DiagramEq.dup_comm)
  rw [HomQ.ofD_comp] at h
  exact h

private theorem HomQ.ofD_dup_assoc :
    (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1)) =
      (HomQ.ofD Diagram.dup) ⊚ ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) := by
  have h : HomQ.ofD (Diagram.dup.comp ((Diagram.dup.tensor (Diagram.id 1)).comp
      (Diagram.cast (Nat.add_assoc 1 1 1)))) =
      HomQ.ofD (Diagram.dup.comp ((Diagram.id 1).tensor Diagram.dup)) :=
    congrArg HomQ.of (Quot.sound DiagramEq.dup_assoc)
  rw [HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_cast, HomQ.ofD_tensor,
    HomQ.ofD_tensor] at h
  change (HomQ.ofD Diagram.dup) ⊚
      (((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1)) ⊚ (HomQ.id ((1 + 1) + 1))) =
    (HomQ.ofD Diagram.dup) ⊚ ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) at h
  rw [HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of])] at h
  exact h

/-! ### Multi-Wire Erasure and Duplication Naturality -/

theorem qeraseN_add (n m : ℕ) :
    qmk (Diagram.eraseN (n + m)) =
      (qmk (Diagram.eraseN n)).tensor (qmk (Diagram.eraseN m)) := by
  apply HomQ.of_inj
  rw [HomQ.of_tensor]
  induction m with
  | zero => exact (HomQ.tensor_id_right _).symm
  | succ m ih =>
    change (HomQ.ofD (Diagram.eraseN (n + m))) ⊠ (HomQ.ofD Diagram.erase) =
      (HomQ.ofD (Diagram.eraseN n)) ⊠
        ((HomQ.ofD (Diagram.eraseN m)) ⊠ (HomQ.ofD Diagram.erase))
    rw [show HomQ.ofD (Diagram.eraseN (n + m)) =
        (HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.ofD (Diagram.eraseN m)) from ih,
      HomQ.tensor_assoc]

theorem qeraseN_one : qmk (Diagram.eraseN 1) = qmk Diagram.erase := by
  apply HomQ.of_inj
  exact HomQ.tensor_id_left (HomQ.ofD Diagram.erase)

/-- Naturality of `eraseN`: every deterministic diagram followed by `eraseN` equals `eraseN`. -/
theorem qcomp_eraseN {n m : ℕ} (d : Diagram n m) :
    (qmk d).comp (qmk (Diagram.eraseN m)) = qmk (Diagram.eraseN n) := by
  induction d with
  | id n => exact qid_comp _
  | @cast n _ h =>
    subst h
    have hr : qmk (Diagram.cast (rfl : n = n)) = qmk (Diagram.id n) := qcast_rfl n
    rw [hr, qid_comp]
  | comp d₁ d₂ ih₁ ih₂ => rw [qmk_comp, qcomp_assoc, ih₂, ih₁]
  | tensor d₁ d₂ ih₁ ih₂ =>
    rw [qmk_tensor, qeraseN_add, qtensor_comp, ih₁, ih₂, ← qeraseN_add]
  | swap n m =>
    rw [qeraseN_add, ← qswap_natural, ← qeraseN_add]
    apply HomQ.of_inj
    rw [HomQ.of_comp]
    change (HomQ.ofD (Diagram.eraseN (n + m))) ⊚ (HomQ.swap 0 0) = _
    rw [HomQ.swap_zero_left]
    exact HomQ.comp_id rfl
  | xor =>
    have h2 : qmk (Diagram.eraseN 2) = (qmk Diagram.erase).tensor (qmk Diagram.erase) := by
      change (qmk (Diagram.eraseN 1)).tensor (qmk Diagram.erase) = _; rw [qeraseN_one]
    rw [qeraseN_one, h2]; exact Quot.sound DiagramEq.xor_erase
  | and =>
    have h2 : qmk (Diagram.eraseN 2) = (qmk Diagram.erase).tensor (qmk Diagram.erase) := by
      change (qmk (Diagram.eraseN 1)).tensor (qmk Diagram.erase) = _; rw [qeraseN_one]
    rw [qeraseN_one, h2]; exact Quot.sound DiagramEq.and_erase
  | falseGate => rw [qeraseN_one]; exact Quot.sound DiagramEq.false_erase
  | trueGate => rw [qeraseN_one]; exact Quot.sound DiagramEq.true_erase
  | dup =>
    apply HomQ.of_inj
    have h1 : HomQ.ofD (Diagram.eraseN 1) = HomQ.ofD Diagram.erase := congrArg HomQ.of qeraseN_one
    have h2 : HomQ.ofD (Diagram.eraseN 2) =
        (HomQ.ofD Diagram.erase) ⊠ (HomQ.ofD Diagram.erase) := by
      change (HomQ.ofD (Diagram.eraseN 1)) ⊠ (HomQ.ofD Diagram.erase) = _; rw [h1]
    rw [HomQ.of_comp]
    change (HomQ.ofD Diagram.dup) ⊚ (HomQ.ofD (Diagram.eraseN 2)) = HomQ.ofD (Diagram.eraseN 1)
    rw [h1, h2]
    calc
      (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.erase) ⊠ (HomQ.ofD Diagram.erase))
        = (HomQ.ofD Diagram.dup) ⊚
            (((HomQ.id 1) ⊠ (HomQ.ofD Diagram.erase)) ⊚
              ((HomQ.ofD Diagram.erase) ⊠ (HomQ.id 0))) := by
          rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
      _ = ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.erase))) ⊚
            (HomQ.ofD Diagram.erase) := by
          rw [← HomQ.comp_assoc (by rfl) (by rfl), HomQ.tensor_id_right]
      _ = HomQ.ofD Diagram.erase := by rw [HomQ.ofD_dup_erase_right, HomQ.id_comp (by rfl)]
  | erase =>
    change (qmk Diagram.erase).comp (qmk (Diagram.id 0)) = _
    rw [qcomp_id, qeraseN_one]

theorem qdupN_one : qmk (Diagram.dupN 1) = qmk Diagram.dup := by
  apply HomQ.of_inj
  change HomQ.ofD (Diagram.dupN (0 + 1)) = HomQ.ofD Diagram.dup
  rw [HomQ.ofD_dupN_succ]
  change ((HomQ.id 0) ⊠ (HomQ.ofD Diagram.dup)) ⊚ (HomQ.ofD (Diagram.middleSwap 0 0 1 1)) =
    HomQ.ofD Diagram.dup
  rw [HomQ.tensor_id_left, HomQ.ofD_middleSwap, HomQ.swap_zero_left, HomQ.tensor_id_left,
    HomQ.id_tensor_id]
  exact HomQ.comp_id rfl

/-- `dupN (a + b)` factors as `(dupN a ⊗ dupN b) ≫ middleSwap a a b b` in `DiagramQuot`. -/
theorem qdupN_add (a b : ℕ) :
    qmk (Diagram.dupN (a + b)) =
      ((qmk (Diagram.dupN a)).tensor (qmk (Diagram.dupN b))).comp
        (qmk (Diagram.middleSwap a a b b)) := by
  apply HomQ.of_inj
  rw [HomQ.of_comp, HomQ.of_tensor]
  change HomQ.ofD (Diagram.dupN (a + b)) =
    ((HomQ.ofD (Diagram.dupN a)) ⊠ (HomQ.ofD (Diagram.dupN b))) ⊚
      (HomQ.ofD (Diagram.middleSwap a a b b))
  rw [HomQ.ofD_middleSwap]
  induction b with
  | zero =>
    change HomQ.ofD (Diagram.dupN a) =
      ((HomQ.ofD (Diagram.dupN a)) ⊠ (HomQ.id 0)) ⊚
        ((HomQ.id a) ⊠ ((HomQ.swap a 0) ⊠ (HomQ.id 0)))
    rw [HomQ.tensor_id_right, HomQ.swap_zero_right, HomQ.tensor_id_right, HomQ.id_tensor_id]
    exact (HomQ.comp_id rfl).symm
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 from rfl, HomQ.ofD_dupN_succ (a + b), HomQ.ofD_dupN_succ b]
    rw [ih, HomQ.ofD_middleSwap, HomQ.ofD_middleSwap]
    have hL :
        ((((HomQ.ofD (Diagram.dupN a)) ⊠ (HomQ.ofD (Diagram.dupN b))) ⊚
            ((HomQ.id a) ⊠ ((HomQ.swap a b) ⊠ (HomQ.id b)))) ⊠ (HomQ.ofD Diagram.dup)) ⊚
          ((HomQ.id (a + b)) ⊠ ((HomQ.swap (a + b) 1) ⊠ (HomQ.id 1))) =
        (((HomQ.ofD (Diagram.dupN a)) ⊠ (HomQ.ofD (Diagram.dupN b))) ⊠ (HomQ.ofD Diagram.dup)) ⊚
          ((((HomQ.id a) ⊠ ((HomQ.swap a b) ⊠ (HomQ.id b))) ⊠ (HomQ.id 2)) ⊚
            ((HomQ.id (a + b)) ⊠ ((HomQ.swap (a + b) 1) ⊠ (HomQ.id 1)))) := by
      have hdup_id : HomQ.ofD Diagram.dup = (HomQ.ofD Diagram.dup) ⊚ (HomQ.id 2) :=
        (HomQ.comp_id rfl).symm
      conv_lhs => arg 1; arg 2; rw [hdup_id]
      rw [← HomQ.tensor_comp (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id, HomQ.swap]; omega)
          (by rfl),
        HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id, HomQ.swap]; omega)
          (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id, HomQ.swap]; omega)]
    have hR :
        ((HomQ.ofD (Diagram.dupN a)) ⊠
          (((HomQ.ofD (Diagram.dupN b)) ⊠ (HomQ.ofD Diagram.dup)) ⊚
            ((HomQ.id b) ⊠ ((HomQ.swap b 1) ⊠ (HomQ.id 1))))) ⊚
          ((HomQ.id a) ⊠ ((HomQ.swap a (b + 1)) ⊠ (HomQ.id (b + 1)))) =
        (((HomQ.ofD (Diagram.dupN a)) ⊠ (HomQ.ofD (Diagram.dupN b))) ⊠ (HomQ.ofD Diagram.dup)) ⊚
          (((HomQ.id (a + a)) ⊠ ((HomQ.id b) ⊠ ((HomQ.swap b 1) ⊠ (HomQ.id 1)))) ⊚
            ((HomQ.id a) ⊠ ((HomQ.swap a (b + 1)) ⊠ (HomQ.id (b + 1))))) := by
      have hda_id : HomQ.ofD (Diagram.dupN a) = (HomQ.ofD (Diagram.dupN a)) ⊚ (HomQ.id (a + a)) :=
        (HomQ.comp_id rfl).symm
      conv_lhs => arg 1; arg 1; rw [hda_id]
      rw [← HomQ.tensor_comp (by rfl)
          (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id, HomQ.swap]; omega),
        ← HomQ.tensor_assoc,
        HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id, HomQ.swap]; omega)
          (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id, HomQ.swap]; omega)]
    rw [hL, hR]
    congr 1
    have hcore :
        (((HomQ.swap a b) ⊠ (HomQ.id b)) ⊠ (HomQ.id 1)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap (a + b) 1)) =
        (((HomQ.id a) ⊠ (HomQ.id b)) ⊠ (HomQ.swap b 1)) ⊚
          ((HomQ.swap a (b + 1)) ⊠ (HomQ.id b)) := by
      rw [HomQ.swap_assoc_left a b 1, HomQ.swap_assoc_right a b 1]
      have hdistL :
          (HomQ.id b) ⊠ (((HomQ.id a) ⊠ (HomQ.swap b 1)) ⊚ ((HomQ.swap a 1) ⊠ (HomQ.id b))) =
          ((HomQ.id b) ⊠ ((HomQ.id a) ⊠ (HomQ.swap b 1))) ⊚
            ((HomQ.id b) ⊠ ((HomQ.swap a 1) ⊠ (HomQ.id b))) := by
        symm
        rw [HomQ.tensor_comp (by rfl)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
          HomQ.id_comp (by rfl)]
      have hdistR :
          (((HomQ.swap a b) ⊠ (HomQ.id 1)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a 1))) ⊠ (HomQ.id b) =
          (((HomQ.swap a b) ⊠ (HomQ.id 1)) ⊠ (HomQ.id b)) ⊚
            (((HomQ.id b) ⊠ (HomQ.swap a 1)) ⊠ (HomQ.id b)) := by
        symm
        rw [HomQ.tensor_comp (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
          (by rfl), HomQ.id_comp (by rfl)]
      rw [hdistL, hdistR,
        ← HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
        ← HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)]
      simp only [HomQ.tensor_assoc]
      congr 1
      rw [← HomQ.tensor_assoc (HomQ.id b) (HomQ.id a), HomQ.id_tensor_id,
        ← HomQ.tensor_assoc (HomQ.id a) (HomQ.id b), HomQ.id_tensor_id,
        HomQ.tensor_comp (by rfl) (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]),
        HomQ.tensor_comp (by rfl) (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]),
        HomQ.id_tensor_id, HomQ.id_tensor_id,
        HomQ.comp_id (by dsimp [HomQ.swap, HomQ.ofD, HomQ.of]),
        HomQ.id_comp (by dsimp [HomQ.swap, HomQ.ofD, HomQ.of]),
        HomQ.id_comp (by dsimp [HomQ.swap, HomQ.ofD, HomQ.of]),
        HomQ.comp_id (by dsimp [HomQ.swap, HomQ.ofD, HomQ.of])]
    have hdist_wrap : ∀ {f g : HomQ}, f.cod = g.dom →
        ((HomQ.id a) ⊠ (f ⊚ g)) ⊠ (HomQ.id 1) =
        (((HomQ.id a) ⊠ f) ⊠ (HomQ.id 1)) ⊚ (((HomQ.id a) ⊠ g) ⊠ (HomQ.id 1)) := by
      intro f g hfg
      symm
      rw [HomQ.tensor_comp (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of]; omega) (by rfl),
        HomQ.id_comp (by rfl), HomQ.tensor_comp (by rfl) hfg, HomQ.id_comp (by rfl)]
    have hwrap := congrArg (fun f ↦ ((HomQ.id a) ⊠ f) ⊠ (HomQ.id 1)) hcore
    rw [hdist_wrap (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
      hdist_wrap (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)] at hwrap
    have hW1 :
        ((HomQ.id a) ⊠ (((HomQ.swap a b) ⊠ (HomQ.id b)) ⊠ (HomQ.id 1))) ⊠ (HomQ.id 1) =
        ((HomQ.id a) ⊠ ((HomQ.swap a b) ⊠ (HomQ.id b))) ⊠ (HomQ.id 2) := by
      simp only [HomQ.tensor_assoc, HomQ.id_tensor_id]
    have hW2 :
        ((HomQ.id a) ⊠ ((HomQ.id b) ⊠ (HomQ.swap (a + b) 1))) ⊠ (HomQ.id 1) =
        (HomQ.id (a + b)) ⊠ ((HomQ.swap (a + b) 1) ⊠ (HomQ.id 1)) := by
      simp only [HomQ.tensor_assoc, ← HomQ.tensor_assoc (HomQ.id a) (HomQ.id b), HomQ.id_tensor_id]
    have hW3 :
        ((HomQ.id a) ⊠ (((HomQ.id a) ⊠ (HomQ.id b)) ⊠ (HomQ.swap b 1))) ⊠ (HomQ.id 1) =
        (HomQ.id (a + a)) ⊠ ((HomQ.id b) ⊠ ((HomQ.swap b 1) ⊠ (HomQ.id 1))) := by
      simp only [HomQ.tensor_assoc]
      rw [← HomQ.tensor_assoc (HomQ.id a) (HomQ.id a), HomQ.id_tensor_id]
    have hW4 :
        ((HomQ.id a) ⊠ ((HomQ.swap a (b + 1)) ⊠ (HomQ.id b))) ⊠ (HomQ.id 1) =
        (HomQ.id a) ⊠ ((HomQ.swap a (b + 1)) ⊠ (HomQ.id (b + 1))) := by
      simp only [HomQ.tensor_assoc, HomQ.id_tensor_id]
    rw [← hW1, ← hW2, ← hW3, ← hW4]
    exact hwrap

theorem qdupN_leftProj (n : ℕ) :
    (qmk (Diagram.dupN n)).comp (qmk (Diagram.leftProj n n)) = qmk (Diagram.id n) := by
  apply HomQ.of_inj
  rw [HomQ.of_comp]
  change (HomQ.ofD (Diagram.dupN n)) ⊚ (HomQ.ofD (Diagram.leftProj n n)) = HomQ.id n
  rw [HomQ.ofD_leftProj n n]
  induction n with
  | zero =>
    change (HomQ.id 0) ⊚ ((HomQ.id 0) ⊠ (HomQ.id 0)) = HomQ.id 0
    rw [HomQ.id_tensor_id, HomQ.id_comp (by rfl)]
  | succ n ih =>
    rw [HomQ.ofD_dupN_succ n]
    change (((HomQ.ofD (Diagram.dupN n)) ⊠ (HomQ.ofD Diagram.dup)) ⊚
        (HomQ.ofD (Diagram.middleSwap n n 1 1))) ⊚
        ((HomQ.id (n + 1)) ⊠ ((HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.ofD Diagram.erase))) =
      HomQ.id (n + 1)
    rw [HomQ.ofD_middleSwap, ← HomQ.id_tensor_id n 1,
      HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
        (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)]
    have hslide :
        ((HomQ.id n) ⊠ ((HomQ.swap n 1) ⊠ (HomQ.id 1))) ⊚
          (((HomQ.id n) ⊠ (HomQ.id 1)) ⊠
            ((HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.ofD Diagram.erase))) =
        ((HomQ.id n) ⊠ (HomQ.ofD (Diagram.eraseN n))) ⊠
          ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.erase)) := by
      simp only [HomQ.tensor_assoc]
      rw [HomQ.tensor_comp (by rfl)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
        HomQ.id_comp (by rfl)]
      congr 1
      rw [← HomQ.tensor_assoc (HomQ.id 1),
        HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
      have hsn := HomQ.swap_natural_eq (HomQ.ofD (Diagram.eraseN n)) (HomQ.id 1) n 0 1 1
      rw [HomQ.swap_zero_left,
        HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id])] at hsn
      rw [← hsn, HomQ.tensor_assoc]
    rw [hslide, HomQ.tensor_comp (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id]) (by rfl),
      ih, HomQ.ofD_dup_erase_right, HomQ.id_tensor_id]

theorem qdupN_rightProj (n : ℕ) :
    (qmk (Diagram.dupN n)).comp (qmk (Diagram.rightProj n n)) = qmk (Diagram.id n) := by
  apply HomQ.of_inj
  rw [HomQ.of_comp]
  change (HomQ.ofD (Diagram.dupN n)) ⊚ (HomQ.ofD (Diagram.rightProj n n)) = HomQ.id n
  rw [HomQ.ofD_rightProj n n]
  induction n with
  | zero =>
    change (HomQ.id 0) ⊚ ((HomQ.id 0) ⊠ (HomQ.id 0)) = HomQ.id 0
    rw [HomQ.id_tensor_id, HomQ.id_comp (by rfl)]
  | succ n ih =>
    rw [HomQ.ofD_dupN_succ n]
    change (((HomQ.ofD (Diagram.dupN n)) ⊠ (HomQ.ofD Diagram.dup)) ⊚
        (HomQ.ofD (Diagram.middleSwap n n 1 1))) ⊚
        (((HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.ofD Diagram.erase)) ⊠ (HomQ.id (n + 1))) =
      HomQ.id (n + 1)
    rw [HomQ.ofD_middleSwap, ← HomQ.id_tensor_id n 1,
      HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
        (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)]
    have hslide :
        ((HomQ.id n) ⊠ ((HomQ.swap n 1) ⊠ (HomQ.id 1))) ⊚
          (((HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.ofD Diagram.erase)) ⊠
            ((HomQ.id n) ⊠ (HomQ.id 1))) =
        ((HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.id n)) ⊠
          ((HomQ.ofD Diagram.erase) ⊠ (HomQ.id 1)) := by
      simp only [HomQ.tensor_assoc]
      rw [HomQ.tensor_comp (by rfl)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
        HomQ.id_comp (by rfl)]
      congr 1
      rw [← HomQ.tensor_assoc (HomQ.ofD Diagram.erase),
        HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
      have hsn := HomQ.swap_natural_eq (HomQ.id n) (HomQ.ofD Diagram.erase) n n 1 0
      rw [HomQ.swap_zero_right,
        HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id])] at hsn
      rw [← hsn, HomQ.tensor_assoc]
    rw [hslide, HomQ.tensor_comp (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of, HomQ.id]) (by rfl),
      ih, HomQ.ofD_dup_erase_left, HomQ.id_tensor_id]

/-- Naturality of `dupN`: duplicating inputs then running `d ⊗ d` equals running `d` then
duplicating outputs. -/
theorem qcomp_dupN {n m : ℕ} (d : Diagram n m) :
    (qmk d).comp (qmk (Diagram.dupN m)) = (qmk (Diagram.dupN n)).comp ((qmk d).tensor (qmk d)) := by
  apply HomQ.of_inj
  rw [HomQ.of_comp, HomQ.of_comp, HomQ.of_tensor]
  change (HomQ.ofD d) ⊚ (HomQ.ofD (Diagram.dupN m)) =
    (HomQ.ofD (Diagram.dupN n)) ⊚ ((HomQ.ofD d) ⊠ (HomQ.ofD d))
  induction d with
  | id n =>
    change (HomQ.id n) ⊚ (HomQ.ofD (Diagram.dupN n)) =
      (HomQ.ofD (Diagram.dupN n)) ⊚ ((HomQ.id n) ⊠ (HomQ.id n))
    rw [HomQ.id_tensor_id, HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
  | cast h =>
    subst h
    rw [HomQ.ofD_cast, HomQ.id_tensor_id, HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
  | comp d₁ d₂ ih₁ ih₂ =>
    rw [HomQ.ofD_comp, HomQ.comp_assoc (by rfl) (by rfl), ih₂,
      ← HomQ.comp_assoc (by rfl) (by rfl), ih₁,
      HomQ.comp_assoc (by rfl) (by rfl), HomQ.tensor_comp (by rfl) (by rfl)]
  | @tensor n₁ m₁ n₂ m₂ d₁ d₂ ih₁ ih₂ =>
    have hm := congrArg HomQ.of (qdupN_add m₁ m₂)
    have hn := congrArg HomQ.of (qdupN_add n₁ n₂)
    rw [HomQ.of_comp, HomQ.of_tensor] at hm hn
    change ((HomQ.ofD d₁) ⊠ (HomQ.ofD d₂)) ⊚ (HomQ.ofD (Diagram.dupN (m₁ + m₂))) =
      (HomQ.ofD (Diagram.dupN (n₁ + n₂))) ⊚
        (((HomQ.ofD d₁) ⊠ (HomQ.ofD d₂)) ⊠ ((HomQ.ofD d₁) ⊠ (HomQ.ofD d₂)))
    rw [show HomQ.ofD (Diagram.dupN (m₁ + m₂)) =
        ((HomQ.ofD (Diagram.dupN m₁)) ⊠ (HomQ.ofD (Diagram.dupN m₂))) ⊚
          (HomQ.ofD (Diagram.middleSwap m₁ m₁ m₂ m₂)) from hm,
      show HomQ.ofD (Diagram.dupN (n₁ + n₂)) =
        ((HomQ.ofD (Diagram.dupN n₁)) ⊠ (HomQ.ofD (Diagram.dupN n₂))) ⊚
          (HomQ.ofD (Diagram.middleSwap n₁ n₁ n₂ n₂)) from hn,
      ← HomQ.comp_assoc (by rfl) (by rfl), HomQ.tensor_comp (by rfl) (by rfl), ih₁, ih₂,
      ← HomQ.tensor_comp (by rfl) (by rfl), HomQ.comp_assoc (by rfl) (by rfl),
      HomQ.comp_assoc (by rfl) (by rfl)]
    congr 1
    rw [HomQ.ofD_middleSwap, HomQ.ofD_middleSwap]
    simp only [HomQ.tensor_assoc]
    have hL1 :
        ((HomQ.ofD d₁) ⊠ ((HomQ.ofD d₁) ⊠ ((HomQ.ofD d₂) ⊠ (HomQ.ofD d₂)))) ⊚
          ((HomQ.id m₁) ⊠ ((HomQ.swap m₁ m₂) ⊠ (HomQ.id m₂))) =
        (HomQ.ofD d₁) ⊠
          (((HomQ.ofD d₁) ⊠ ((HomQ.ofD d₂) ⊠ (HomQ.ofD d₂))) ⊚
            ((HomQ.swap m₁ m₂) ⊠ (HomQ.id m₂))) := by
      rw [HomQ.tensor_comp (by rfl)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
        HomQ.comp_id (by rfl)]
    have hR1 :
        ((HomQ.id n₁) ⊠ ((HomQ.swap n₁ n₂) ⊠ (HomQ.id n₂))) ⊚
          ((HomQ.ofD d₁) ⊠ ((HomQ.ofD d₂) ⊠ ((HomQ.ofD d₁) ⊠ (HomQ.ofD d₂)))) =
        (HomQ.ofD d₁) ⊠
          (((HomQ.swap n₁ n₂) ⊠ (HomQ.id n₂)) ⊚
            ((HomQ.ofD d₂) ⊠ ((HomQ.ofD d₁) ⊠ (HomQ.ofD d₂)))) := by
      rw [HomQ.tensor_comp (by rfl)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
        HomQ.id_comp (by rfl)]
    rw [hL1, hR1]
    congr 1
    rw [← HomQ.tensor_assoc (HomQ.ofD d₁) (HomQ.ofD d₂),
      ← HomQ.tensor_assoc (HomQ.ofD d₂) (HomQ.ofD d₁),
      HomQ.tensor_comp (by rfl) (by rfl), HomQ.tensor_comp (by rfl) (by rfl),
      HomQ.comp_id (by rfl), HomQ.id_comp (by rfl)]
    congr 1
    exact HomQ.swap_natural (HomQ.ofD d₁) (HomQ.ofD d₂)
  | swap a b =>
    have hba := congrArg HomQ.of (qdupN_add b a)
    have hab := congrArg HomQ.of (qdupN_add a b)
    rw [HomQ.of_comp, HomQ.of_tensor] at hba hab
    have hsn := HomQ.swap_natural_eq (HomQ.ofD (Diagram.dupN a))
      (HomQ.ofD (Diagram.dupN b)) a (a + a) b (b + b)
    change (HomQ.swap a b) ⊚ (HomQ.ofD (Diagram.dupN (b + a))) =
      (HomQ.ofD (Diagram.dupN (a + b))) ⊚ ((HomQ.swap a b) ⊠ (HomQ.swap a b))
    rw [show HomQ.ofD (Diagram.dupN (b + a)) =
        ((HomQ.ofD (Diagram.dupN b)) ⊠ (HomQ.ofD (Diagram.dupN a))) ⊚
          (HomQ.ofD (Diagram.middleSwap b b a a)) from hba,
      show HomQ.ofD (Diagram.dupN (a + b)) =
        ((HomQ.ofD (Diagram.dupN a)) ⊠ (HomQ.ofD (Diagram.dupN b))) ⊚
          (HomQ.ofD (Diagram.middleSwap a a b b)) from hab,
      ← HomQ.comp_assoc (by rfl) (by rfl), ← hsn,
      HomQ.comp_assoc (by rfl) (by rfl), HomQ.comp_assoc (by rfl) (by rfl)]
    congr 1
    rw [HomQ.ofD_middleSwap, HomQ.ofD_middleSwap]
    rw [HomQ.swap_assoc_left a a (b + b), HomQ.swap_assoc_right a b b]
    have hd1 :
        (HomQ.id a) ⊠ (((HomQ.swap a b) ⊠ (HomQ.id b)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a b))) =
        ((HomQ.id a) ⊠ ((HomQ.swap a b) ⊠ (HomQ.id b))) ⊚
          ((HomQ.id a) ⊠ ((HomQ.id b) ⊠ (HomQ.swap a b))) := by
      symm
      rw [HomQ.tensor_comp (by rfl)
        (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
        HomQ.id_comp (by rfl)]
    have hd2 :
        (((HomQ.swap a b) ⊠ (HomQ.id b)) ⊚ ((HomQ.id b) ⊠ (HomQ.swap a b))) ⊠ (HomQ.id a) =
        (((HomQ.swap a b) ⊠ (HomQ.id b)) ⊠ (HomQ.id a)) ⊚
          (((HomQ.id b) ⊠ (HomQ.swap a b)) ⊠ (HomQ.id a)) := by
      symm
      rw [HomQ.tensor_comp (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
        (by rfl), HomQ.id_comp (by rfl)]
    rw [hd1, hd2]
    set P1 := (HomQ.id a) ⊠ ((HomQ.swap a b) ⊠ (HomQ.id b))
    set P2 := (HomQ.id a) ⊠ ((HomQ.id b) ⊠ (HomQ.swap a b))
    set Q1 := ((HomQ.swap a b) ⊠ (HomQ.id b)) ⊠ (HomQ.id a)
    set Q2 := ((HomQ.id b) ⊠ (HomQ.swap a b)) ⊠ (HomQ.id a)
    set M := (HomQ.id b) ⊠ ((HomQ.swap b a) ⊠ (HomQ.id a))
    have hP12 : P1.cod = P2.dom := by
      dsimp [P1, P2, HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega
    have hQ12 : Q1.cod = Q2.dom := by
      dsimp [Q1, Q2, HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega
    have hP2Q1 : P2.cod = Q1.dom := by
      dsimp [P2, Q1, HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega
    have hQ2M : Q2.cod = M.dom := by
      dsimp [Q2, M, HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega
    have hcancel : Q2 ⊚ M = HomQ.id (b + (b + a) + a) := by
      dsimp only [Q2, M]
      simp only [HomQ.tensor_assoc]
      rw [HomQ.tensor_comp (by rfl) (by rfl),
        HomQ.id_comp (by rfl),
        HomQ.tensor_comp (by rfl) (by rfl), HomQ.swap_swap, HomQ.id_comp (by rfl),
        HomQ.id_tensor_id, HomQ.id_tensor_id]
      congr 1; omega
    have hP2Q1_eq : P2 ⊚ Q1 = (HomQ.swap a b) ⊠ (HomQ.swap a b) := by
      dsimp only [P2, Q1]
      rw [← HomQ.tensor_assoc (HomQ.id a) (HomQ.id b), HomQ.id_tensor_id,
        HomQ.tensor_assoc (HomQ.swap a b) (HomQ.id b) (HomQ.id a), HomQ.id_tensor_id,
        HomQ.tensor_comp (by rfl) (by rfl),
        HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
    calc
      ((P1 ⊚ P2) ⊚ (Q1 ⊚ Q2)) ⊚ M
        = (P1 ⊚ P2) ⊚ ((Q1 ⊚ Q2) ⊚ M) := HomQ.comp_assoc
            (by rw [HomQ.comp_cod hP12, HomQ.comp_dom]; exact hP2Q1)
            (by rw [HomQ.comp_cod hQ12]; exact hQ2M)
      _ = (P1 ⊚ P2) ⊚ (Q1 ⊚ (Q2 ⊚ M)) := by congr 1; exact HomQ.comp_assoc hQ12 hQ2M
      _ = (P1 ⊚ P2) ⊚ Q1 := by
            rw [hcancel,
              HomQ.comp_id (by
                dsimp [Q1, HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)]
      _ = P1 ⊚ (P2 ⊚ Q1) := HomQ.comp_assoc hP12 hP2Q1
      _ = P1 ⊚ ((HomQ.swap a b) ⊠ (HomQ.swap a b)) := by rw [hP2Q1_eq]
  | xor =>
    have h1 : HomQ.ofD (Diagram.dupN 1) = HomQ.ofD Diagram.dup := congrArg HomQ.of qdupN_one
    rw [h1]
    have hx : HomQ.ofD (Diagram.xor.comp Diagram.dup) =
        HomQ.ofD ((Diagram.dupN 2).comp (Diagram.xor.tensor Diagram.xor)) :=
      congrArg HomQ.of (Quot.sound DiagramEq.xor_dup)
    rw [HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_tensor] at hx
    exact hx
  | and =>
    have h1 : HomQ.ofD (Diagram.dupN 1) = HomQ.ofD Diagram.dup := congrArg HomQ.of qdupN_one
    rw [h1]
    have ha : HomQ.ofD (Diagram.and.comp Diagram.dup) =
        HomQ.ofD ((Diagram.dupN 2).comp (Diagram.and.tensor Diagram.and)) :=
      congrArg HomQ.of (Quot.sound DiagramEq.and_dup)
    rw [HomQ.ofD_comp, HomQ.ofD_comp, HomQ.ofD_tensor] at ha
    exact ha
  | falseGate =>
    have h1 : HomQ.ofD (Diagram.dupN 1) = HomQ.ofD Diagram.dup := congrArg HomQ.of qdupN_one
    rw [h1]
    change (HomQ.ofD Diagram.falseGate) ⊚ (HomQ.ofD Diagram.dup) =
      (HomQ.id 0) ⊚ ((HomQ.ofD Diagram.falseGate) ⊠ (HomQ.ofD Diagram.falseGate))
    rw [HomQ.id_comp (by rfl)]
    have hf : HomQ.ofD (Diagram.falseGate.comp Diagram.dup) =
        HomQ.ofD (Diagram.falseGate.tensor Diagram.falseGate) :=
      congrArg HomQ.of (Quot.sound DiagramEq.false_dup)
    rw [HomQ.ofD_comp, HomQ.ofD_tensor] at hf
    exact hf
  | trueGate =>
    have h1 : HomQ.ofD (Diagram.dupN 1) = HomQ.ofD Diagram.dup := congrArg HomQ.of qdupN_one
    rw [h1]
    change (HomQ.ofD Diagram.trueGate) ⊚ (HomQ.ofD Diagram.dup) =
      (HomQ.id 0) ⊚ ((HomQ.ofD Diagram.trueGate) ⊠ (HomQ.ofD Diagram.trueGate))
    rw [HomQ.id_comp (by rfl)]
    have ht : HomQ.ofD (Diagram.trueGate.comp Diagram.dup) =
        HomQ.ofD (Diagram.trueGate.tensor Diagram.trueGate) :=
      congrArg HomQ.of (Quot.sound DiagramEq.true_dup)
    rw [HomQ.ofD_comp, HomQ.ofD_tensor] at ht
    exact ht
  | erase =>
    have h1 : HomQ.ofD (Diagram.dupN 1) = HomQ.ofD Diagram.dup := congrArg HomQ.of qdupN_one
    rw [h1]
    change (HomQ.ofD Diagram.erase) ⊚ (HomQ.id 0) =
      (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.erase) ⊠ (HomQ.ofD Diagram.erase))
    rw [HomQ.comp_id (by rfl)]
    have he := congrArg HomQ.of (qcomp_eraseN Diagram.dup)
    have he1 : HomQ.ofD (Diagram.eraseN 1) = HomQ.ofD Diagram.erase := congrArg HomQ.of qeraseN_one
    have he2 : HomQ.ofD (Diagram.eraseN 2) =
        (HomQ.ofD Diagram.erase) ⊠ (HomQ.ofD Diagram.erase) := by
      change (HomQ.ofD (Diagram.eraseN 1)) ⊠ (HomQ.ofD Diagram.erase) = _; rw [he1]
    rw [HomQ.of_comp] at he
    change (HomQ.ofD Diagram.dup) ⊚ (HomQ.ofD (Diagram.eraseN 2)) =
      HomQ.ofD (Diagram.eraseN 1) at he
    rw [he1, he2] at he
    exact he.symm
  | dup =>
    have h1 : HomQ.ofD (Diagram.dupN 1) = HomQ.ofD Diagram.dup := congrArg HomQ.of qdupN_one
    have h2 : HomQ.ofD (Diagram.dupN 2) =
        ((HomQ.ofD Diagram.dup) ⊠ (HomQ.ofD Diagram.dup)) ⊚
          ((HomQ.id 1) ⊠ ((HomQ.swap 1 1) ⊠ (HomQ.id 1))) := by
      have h := congrArg HomQ.of (qdupN_add 1 1)
      rw [HomQ.of_comp, HomQ.of_tensor] at h
      change HomQ.ofD (Diagram.dupN 2) =
        ((HomQ.ofD (Diagram.dupN 1)) ⊠ (HomQ.ofD (Diagram.dupN 1))) ⊚
          (HomQ.ofD (Diagram.middleSwap 1 1 1 1)) at h
      rw [h1, HomQ.ofD_middleSwap] at h
      exact h
    rw [h1, h2]
    have hdup2 :
        (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.ofD Diagram.dup)) =
        ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) ⊚
          (((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) ⊠ (HomQ.id 1)) := by
      calc
        (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.ofD Diagram.dup))
          = (HomQ.ofD Diagram.dup) ⊚
              (((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1)) ⊚
                ((HomQ.id 2) ⊠ (HomQ.ofD Diagram.dup))) := by
            rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.comp_id (by rfl), HomQ.id_comp (by rfl)]
        _ = ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup))) ⊚
              (((HomQ.id 1) ⊠ (HomQ.id 1)) ⊠ (HomQ.ofD Diagram.dup)) := by
            rw [← HomQ.comp_assoc (by rfl) (by rfl), HomQ.ofD_dup_assoc, HomQ.id_tensor_id]
        _ = (HomQ.ofD Diagram.dup) ⊚
              ((HomQ.id 1) ⊠
                ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)))) := by
            rw [HomQ.comp_assoc (by rfl) (by rfl), HomQ.tensor_assoc,
              HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
        _ = (HomQ.ofD Diagram.dup) ⊚
              ((HomQ.id 1) ⊠
                ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1)))) := by
            rw [HomQ.ofD_dup_assoc]
        _ = ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) ⊚
              (((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) ⊠ (HomQ.id 1)) := by
            have hstep :
                (HomQ.id 1) ⊠
                  ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) =
                ((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) ⊚
                  ((HomQ.id 1) ⊠ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) := by
              rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
            rw [hstep, ← HomQ.comp_assoc (by rfl) (by rfl), ← HomQ.ofD_dup_assoc,
              ← HomQ.tensor_assoc]
    calc
      (HomQ.ofD Diagram.dup) ⊚
          (((HomQ.ofD Diagram.dup) ⊠ (HomQ.ofD Diagram.dup)) ⊚
            ((HomQ.id 1) ⊠ ((HomQ.swap 1 1) ⊠ (HomQ.id 1))))
        = (((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) ⊚
            (((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) ⊠ (HomQ.id 1))) ⊚
            (((HomQ.id 1) ⊠ (HomQ.swap 1 1)) ⊠ (HomQ.id 1)) := by
          rw [← HomQ.comp_assoc (by rfl) (by rfl), hdup2, ← HomQ.tensor_assoc]
      _ = ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) ⊚
            ((((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) ⊚ ((HomQ.id 1) ⊠ (HomQ.swap 1 1))) ⊠
              (HomQ.id 1)) := by
          rw [HomQ.comp_assoc (by rw [HomQ.comp_cod rfl]; rfl) (by rfl),
            HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
      _ = ((HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.id 1))) ⊚
            (((HomQ.id 1) ⊠ (HomQ.ofD Diagram.dup)) ⊠ (HomQ.id 1)) := by
          rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.ofD_dup_comm]
      _ = (HomQ.ofD Diagram.dup) ⊚ ((HomQ.ofD Diagram.dup) ⊠ (HomQ.ofD Diagram.dup)) :=
          hdup2.symm

/-! ### Cartesian Product Universal Property in `DiagramQuot` -/

/-- Universal pairing morphism `⟨f, g⟩ = dupN k ≫ (f ⊗ g)` in `DiagramQuot`. -/
@[expose] def qpair {k n m : ℕ} (f : DiagramQuot k n) (g : DiagramQuot k m) :
    DiagramQuot k (n + m) :=
  (qmk (Diagram.dupN k)).comp (f.tensor g)

theorem qpair_leftProj {k n m : ℕ} (f : DiagramQuot k n) (g : DiagramQuot k m) :
    (qpair f g).comp (qmk (Diagram.leftProj n m)) = f := by
  apply HomQ.of_inj
  have hg : (HomQ.of g) ⊚ (HomQ.ofD (Diagram.eraseN m)) = HomQ.ofD (Diagram.eraseN k) := by
    induction g using Quot.ind with
    | _ dg =>
      have h := congrArg HomQ.of (qcomp_eraseN dg)
      rw [HomQ.of_comp] at h
      exact h
  have hdup : (HomQ.ofD (Diagram.dupN k)) ⊚
      ((HomQ.id k) ⊠ (HomQ.ofD (Diagram.eraseN k))) = HomQ.id k := by
    have h := congrArg HomQ.of (qdupN_leftProj k)
    rw [HomQ.of_comp] at h
    change (HomQ.ofD (Diagram.dupN k)) ⊚ (HomQ.ofD (Diagram.leftProj k k)) = HomQ.id k at h
    rwa [HomQ.ofD_leftProj] at h
  rw [qpair, HomQ.of_comp, HomQ.of_comp, HomQ.of_tensor]
  change ((HomQ.ofD (Diagram.dupN k)) ⊚ ((HomQ.of f) ⊠ (HomQ.of g))) ⊚
      (HomQ.ofD (Diagram.leftProj n m)) = HomQ.of f
  rw [HomQ.ofD_leftProj, HomQ.comp_assoc (by rfl) (by rfl), HomQ.tensor_comp (by rfl) (by rfl),
    HomQ.comp_id (by rfl), hg]
  have hf_id : HomQ.of f = (HomQ.id k) ⊚ (HomQ.of f) := (HomQ.id_comp rfl).symm
  have he_id : HomQ.ofD (Diagram.eraseN k) = (HomQ.ofD (Diagram.eraseN k)) ⊚ (HomQ.id 0) :=
    (HomQ.comp_id rfl).symm
  conv_lhs => arg 2; arg 1; rw [hf_id]
  conv_lhs => arg 2; arg 2; rw [he_id]
  rw [← HomQ.tensor_comp (by rfl) (by rfl), ← HomQ.comp_assoc (by rfl) (by rfl), hdup,
    HomQ.tensor_id_right, HomQ.id_comp (by rfl)]

theorem qpair_rightProj {k n m : ℕ} (f : DiagramQuot k n) (g : DiagramQuot k m) :
    (qpair f g).comp (qmk (Diagram.rightProj n m)) = g := by
  apply HomQ.of_inj
  have hf : (HomQ.of f) ⊚ (HomQ.ofD (Diagram.eraseN n)) = HomQ.ofD (Diagram.eraseN k) := by
    induction f using Quot.ind with
    | _ df =>
      have h := congrArg HomQ.of (qcomp_eraseN df)
      rw [HomQ.of_comp] at h
      exact h
  have hdup : (HomQ.ofD (Diagram.dupN k)) ⊚
      ((HomQ.ofD (Diagram.eraseN k)) ⊠ (HomQ.id k)) = HomQ.id k := by
    have h := congrArg HomQ.of (qdupN_rightProj k)
    rw [HomQ.of_comp] at h
    change (HomQ.ofD (Diagram.dupN k)) ⊚ (HomQ.ofD (Diagram.rightProj k k)) = HomQ.id k at h
    rwa [HomQ.ofD_rightProj] at h
  rw [qpair, HomQ.of_comp, HomQ.of_comp, HomQ.of_tensor]
  change ((HomQ.ofD (Diagram.dupN k)) ⊚ ((HomQ.of f) ⊠ (HomQ.of g))) ⊚
      (HomQ.ofD (Diagram.rightProj n m)) = HomQ.of g
  rw [HomQ.ofD_rightProj, HomQ.comp_assoc (by rfl) (by rfl), HomQ.tensor_comp (by rfl) (by rfl),
    HomQ.comp_id (by rfl), hf]
  have hg_id : HomQ.of g = (HomQ.id k) ⊚ (HomQ.of g) := (HomQ.id_comp rfl).symm
  have he_id : HomQ.ofD (Diagram.eraseN k) = (HomQ.ofD (Diagram.eraseN k)) ⊚ (HomQ.id 0) :=
    (HomQ.comp_id rfl).symm
  conv_lhs => arg 2; arg 1; rw [he_id]
  conv_lhs => arg 2; arg 2; rw [hg_id]
  rw [← HomQ.tensor_comp (by rfl) (by rfl), ← HomQ.comp_assoc (by rfl) (by rfl), hdup,
    HomQ.tensor_id_left, HomQ.id_comp (by rfl)]

theorem qpair_eta {k n m : ℕ} (h : DiagramQuot k (n + m)) :
    qpair (h.comp (qmk (Diagram.leftProj n m))) (h.comp (qmk (Diagram.rightProj n m))) = h := by
  induction h using DiagramQuot.ind with
  | _ d =>
    apply HomQ.of_inj
    have hdn := congrArg HomQ.of (qcomp_dupN d)
    have hadd := congrArg HomQ.of (qdupN_add n m)
    have hl := congrArg HomQ.of (qdupN_leftProj n)
    have hr := congrArg HomQ.of (qdupN_rightProj m)
    rw [HomQ.of_comp] at hl hr
    change (HomQ.ofD (Diagram.dupN n)) ⊚ (HomQ.ofD (Diagram.leftProj n n)) = HomQ.id n at hl
    change (HomQ.ofD (Diagram.dupN m)) ⊚ (HomQ.ofD (Diagram.rightProj m m)) = HomQ.id m at hr
    rw [HomQ.ofD_leftProj] at hl; rw [HomQ.ofD_rightProj] at hr
    rw [qpair, HomQ.of_comp, HomQ.of_tensor, HomQ.of_comp, HomQ.of_comp,
      ← HomQ.tensor_comp (by rfl) (by rfl), ← HomQ.comp_assoc (by rfl) (by rfl)]
    rw [HomQ.of_comp, HomQ.of_comp, HomQ.of_tensor] at hdn
    rw [← hdn, HomQ.comp_assoc (by rfl) (by rfl)]
    rw [HomQ.of_comp, HomQ.of_tensor] at hadd
    change (HomQ.ofD d) ⊚ ((HomQ.ofD (Diagram.dupN (n + m))) ⊚
        ((HomQ.ofD (Diagram.leftProj n m)) ⊠ (HomQ.ofD (Diagram.rightProj n m)))) = HomQ.ofD d
    have hmid :
        (HomQ.ofD (Diagram.dupN (n + m))) ⊚
          ((HomQ.ofD (Diagram.leftProj n m)) ⊠ (HomQ.ofD (Diagram.rightProj n m))) =
        HomQ.id (n + m) := by
      rw [show HomQ.ofD (Diagram.dupN (n + m)) =
          ((HomQ.ofD (Diagram.dupN n)) ⊠ (HomQ.ofD (Diagram.dupN m))) ⊚
            (HomQ.ofD (Diagram.middleSwap n n m m)) from hadd,
        HomQ.ofD_leftProj, HomQ.ofD_rightProj, HomQ.ofD_middleSwap,
        HomQ.comp_assoc (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)
          (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega)]
      have hslide :
          ((HomQ.id n) ⊠ ((HomQ.swap n m) ⊠ (HomQ.id m))) ⊚
            (((HomQ.id n) ⊠ (HomQ.ofD (Diagram.eraseN m))) ⊠
              ((HomQ.ofD (Diagram.eraseN n)) ⊠ (HomQ.id m))) =
          ((HomQ.id n) ⊠ (HomQ.ofD (Diagram.eraseN n))) ⊠
            ((HomQ.ofD (Diagram.eraseN m)) ⊠ (HomQ.id m)) := by
        simp only [HomQ.tensor_assoc]
        rw [HomQ.tensor_comp (by rfl)
            (by dsimp [HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega),
          HomQ.id_comp (by rfl)]
        congr 1
        rw [← HomQ.tensor_assoc (HomQ.ofD (Diagram.eraseN m)),
          HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
        have hsn := HomQ.swap_natural_eq (HomQ.ofD (Diagram.eraseN n))
          (HomQ.ofD (Diagram.eraseN m)) n 0 m 0
        rw [HomQ.swap_zero_left,
          HomQ.comp_id (by dsimp [HomQ.tensor, HomQ.ofD, HomQ.of])] at hsn
        rw [← hsn, HomQ.tensor_assoc]
      rw [hslide, HomQ.tensor_comp (by rfl) (by rfl), hl, hr, HomQ.id_tensor_id]
    rw [hmid, HomQ.comp_id (by rfl)]

theorem qpair_ext {k n m : ℕ} {h₁ h₂ : DiagramQuot k (n + m)}
    (hL : h₁.comp (qmk (Diagram.leftProj n m)) = h₂.comp (qmk (Diagram.leftProj n m)))
    (hR : h₁.comp (qmk (Diagram.rightProj n m)) = h₂.comp (qmk (Diagram.rightProj n m))) :
    h₁ = h₂ := by
  rw [← qpair_eta h₁, ← qpair_eta h₂, hL, hR]

theorem qcomp_qpair {r k n m : ℕ} (u : DiagramQuot r k)
    (f : DiagramQuot k n) (g : DiagramQuot k m) :
    u.comp (qpair f g) = qpair (u.comp f) (u.comp g) := by
  induction u using DiagramQuot.ind with
  | _ du =>
    unfold qpair
    rw [← qcomp_assoc, qcomp_dupN du, qcomp_assoc, qtensor_comp]

theorem qprojWire_ext {n m : ℕ} {f g : DiagramQuot n m}
    (h : ∀ i : Fin m, f.comp (qmk (Diagram.projWire i)) = g.comp (qmk (Diagram.projWire i))) :
    f = g := by
  induction m with
  | zero =>
    have hf : f = qmk (Diagram.eraseN n) := by
      induction f using DiagramQuot.ind with
      | _ d => simpa only [Diagram.eraseN_zero, qcomp_id] using qcomp_eraseN d
    have hg : g = qmk (Diagram.eraseN n) := by
      induction g using DiagramQuot.ind with
      | _ d => simpa only [Diagram.eraseN_zero, qcomp_id] using qcomp_eraseN d
    rw [hf, hg]
  | succ m ih =>
    apply qpair_ext
    · apply ih
      intro i
      have hi := h (Fin.castAdd 1 i)
      rw [Diagram.projWire_succ] at hi
      have hlt : (Fin.castAdd 1 i).val < m := i.isLt
      simp only [hlt, ↓reduceDIte] at hi
      have hfin : (⟨(Fin.castAdd 1 i).val, hlt⟩ : Fin m) = i := Fin.ext rfl
      rw [hfin] at hi
      simpa only [qmk_comp, qcomp_assoc] using hi
    · have hm := h ⟨m, Nat.lt_succ_self m⟩
      rw [Diagram.projWire_succ] at hm
      simp only [lt_irrefl, ↓reduceDIte] at hm
      exact hm

theorem qpair_swap {k n m : ℕ} (f : DiagramQuot k n) (g : DiagramQuot k m) :
    (qpair f g).comp (qmk (Diagram.swap n m)) = qpair g f := by
  apply HomQ.of_inj
  rw [qpair, qpair, HomQ.of_comp, HomQ.of_comp, HomQ.of_comp, HomQ.of_tensor, HomQ.of_tensor]
  have hsn := HomQ.swap_natural_eq (HomQ.of f) (HomQ.of g) k n k m
  change ((HomQ.ofD (Diagram.dupN k)) ⊚ ((HomQ.of f) ⊠ (HomQ.of g))) ⊚ (HomQ.swap n m) =
    (HomQ.ofD (Diagram.dupN k)) ⊚ ((HomQ.of g) ⊠ (HomQ.of f))
  rw [HomQ.comp_assoc (by rfl) (by rfl), hsn, ← HomQ.comp_assoc (by rfl) (by rfl)]
  congr 1
  clear f g hsn n m
  induction k with
  | zero =>
    change (HomQ.id 0) ⊚ (HomQ.swap 0 0) = HomQ.id 0
    rw [HomQ.swap_zero_left, HomQ.comp_id (by rfl)]
  | succ k ih =>
    rw [HomQ.ofD_dupN_succ k]
    rw [HomQ.comp_assoc (by rfl) (by rfl), HomQ.ofD_middleSwap]
    have hsw :
        ((HomQ.id k) ⊠ ((HomQ.swap k 1) ⊠ (HomQ.id 1))) ⊚ (HomQ.swap (k + 1) (k + 1)) =
        ((HomQ.swap k k) ⊠ (HomQ.swap 1 1)) ⊚
          ((HomQ.id k) ⊠ ((HomQ.swap k 1) ⊠ (HomQ.id 1))) := by
      rw [HomQ.swap_assoc_left k 1 (k + 1), HomQ.swap_assoc_right 1 k 1,
        HomQ.swap_assoc_right k k 1]
      have hd1 :
          (HomQ.id k) ⊠ (((HomQ.swap 1 k) ⊠ (HomQ.id 1)) ⊚ ((HomQ.id k) ⊠ (HomQ.swap 1 1))) =
          ((HomQ.id k) ⊠ ((HomQ.swap 1 k) ⊠ (HomQ.id 1))) ⊚
            ((HomQ.id k) ⊠ ((HomQ.id k) ⊠ (HomQ.swap 1 1))) := by
        symm
        rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
      have hd2 :
          (((HomQ.swap k k) ⊠ (HomQ.id 1)) ⊚ ((HomQ.id k) ⊠ (HomQ.swap k 1))) ⊠ (HomQ.id 1) =
          (((HomQ.swap k k) ⊠ (HomQ.id 1)) ⊠ (HomQ.id 1)) ⊚
            (((HomQ.id k) ⊠ (HomQ.swap k 1)) ⊠ (HomQ.id 1)) := by
        symm
        rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl)]
      rw [hd1, hd2]
      set A := (HomQ.id k) ⊠ ((HomQ.swap k 1) ⊠ (HomQ.id 1))
      set B := (HomQ.id k) ⊠ ((HomQ.swap 1 k) ⊠ (HomQ.id 1))
      set C := (HomQ.id k) ⊠ ((HomQ.id k) ⊠ (HomQ.swap 1 1))
      set D := ((HomQ.swap k k) ⊠ (HomQ.id 1)) ⊠ (HomQ.id 1)
      set E := ((HomQ.id k) ⊠ (HomQ.swap k 1)) ⊠ (HomQ.id 1)
      have hAB : A.cod = B.dom := rfl
      have hBC : B.cod = C.dom := rfl
      have hCD : C.cod = D.dom := by
        dsimp [C, D, HomQ.tensor, HomQ.id, HomQ.swap, HomQ.ofD, HomQ.of]; omega
      have hDE : D.cod = E.dom := rfl
      have hcancel : A ⊚ B = HomQ.id (k + (k + 1 + 1)) := by
        dsimp only [A, B]
        rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl),
          HomQ.tensor_comp (by rfl) (by rfl), HomQ.swap_swap, HomQ.id_comp (by rfl),
          HomQ.id_tensor_id, HomQ.id_tensor_id]
      have hCD_eq : C ⊚ D = (HomQ.swap k k) ⊠ (HomQ.swap 1 1) := by
        dsimp only [C, D]
        rw [← HomQ.tensor_assoc (HomQ.id k) (HomQ.id k), HomQ.id_tensor_id,
          HomQ.tensor_assoc (HomQ.swap k k) (HomQ.id 1) (HomQ.id 1), HomQ.id_tensor_id,
          HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
      have hEA : E = A := HomQ.tensor_assoc (HomQ.id k) (HomQ.swap k 1) (HomQ.id 1)
      calc
        A ⊚ ((B ⊚ C) ⊚ (D ⊚ E))
          = (A ⊚ (B ⊚ C)) ⊚ (D ⊚ E) := (HomQ.comp_assoc
              (by rw [HomQ.comp_dom]; exact hAB)
              (by rw [HomQ.comp_cod hBC, HomQ.comp_dom]; exact hCD)).symm
        _ = ((A ⊚ B) ⊚ C) ⊚ (D ⊚ E) := by congr 1; exact (HomQ.comp_assoc hAB hBC).symm
        _ = C ⊚ (D ⊚ E) := by rw [hcancel, HomQ.id_comp (by rfl)]
        _ = (C ⊚ D) ⊚ E := (HomQ.comp_assoc hCD hDE).symm
        _ = ((HomQ.swap k k) ⊠ (HomQ.swap 1 1)) ⊚ A := by rw [hCD_eq, hEA]
    rw [hsw, ← HomQ.comp_assoc (by rfl) (by rfl),
      HomQ.tensor_comp (by rfl) (by rfl), ih, HomQ.ofD_dup_comm]

theorem qcast_leftProj (a b c : ℕ) :
    (qcast (Nat.add_assoc a b c)).comp (qmk (Diagram.leftProj a (b + c))) =
      (qmk (Diagram.leftProj (a + b) c)).comp (qmk (Diagram.leftProj a b)) := by
  apply HomQ.of_inj
  rw [HomQ.of_comp, HomQ.of_comp, HomQ.of_cast]
  change (HomQ.id ((a + b) + c)) ⊚ (HomQ.ofD (Diagram.leftProj a (b + c))) =
    (HomQ.ofD (Diagram.leftProj (a + b) c)) ⊚ (HomQ.ofD (Diagram.leftProj a b))
  rw [HomQ.ofD_leftProj, HomQ.ofD_leftProj, HomQ.ofD_leftProj,
    HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of]; omega)]
  have he := congrArg HomQ.of (qeraseN_add b c)
  rw [HomQ.of_tensor] at he
  change (HomQ.id a) ⊠ (HomQ.ofD (Diagram.eraseN (b + c))) = _
  rw [show HomQ.ofD (Diagram.eraseN (b + c)) =
      (HomQ.ofD (Diagram.eraseN b)) ⊠ (HomQ.ofD (Diagram.eraseN c)) from he]
  calc
    (HomQ.id a) ⊠ ((HomQ.ofD (Diagram.eraseN b)) ⊠ (HomQ.ofD (Diagram.eraseN c)))
      = ((HomQ.id a) ⊠ (HomQ.id b) ⊠ (HomQ.ofD (Diagram.eraseN c))) ⊚
          (((HomQ.id a) ⊠ (HomQ.ofD (Diagram.eraseN b))) ⊠ (HomQ.id 0)) := by
        rw [HomQ.tensor_assoc (HomQ.id a) (HomQ.id b),
          HomQ.tensor_assoc (HomQ.id a) (HomQ.ofD (Diagram.eraseN b)),
          HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl),
          HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
    _ = ((HomQ.id (a + b)) ⊠ (HomQ.ofD (Diagram.eraseN c))) ⊚
          ((HomQ.id a) ⊠ (HomQ.ofD (Diagram.eraseN b))) := by
        rw [HomQ.id_tensor_id, HomQ.tensor_id_right]

theorem qcast_rightProj_leftProj (a b c : ℕ) :
    ((qcast (Nat.add_assoc a b c)).comp (qmk (Diagram.rightProj a (b + c)))).comp
        (qmk (Diagram.leftProj b c)) =
      (qmk (Diagram.leftProj (a + b) c)).comp (qmk (Diagram.rightProj a b)) := by
  apply HomQ.of_inj
  rw [HomQ.of_comp, HomQ.of_comp, HomQ.of_comp, HomQ.of_cast]
  change ((HomQ.id ((a + b) + c)) ⊚ (HomQ.ofD (Diagram.rightProj a (b + c)))) ⊚
      (HomQ.ofD (Diagram.leftProj b c)) =
    (HomQ.ofD (Diagram.leftProj (a + b) c)) ⊚ (HomQ.ofD (Diagram.rightProj a b))
  rw [HomQ.ofD_leftProj, HomQ.ofD_leftProj, HomQ.ofD_rightProj, HomQ.ofD_rightProj,
    HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of]; omega),
    ← HomQ.id_tensor_id b c, ← HomQ.id_tensor_id a b]
  calc
    ((HomQ.ofD (Diagram.eraseN a)) ⊠ ((HomQ.id b) ⊠ (HomQ.id c))) ⊚
        ((HomQ.id b) ⊠ (HomQ.ofD (Diagram.eraseN c)))
      = ((HomQ.ofD (Diagram.eraseN a)) ⊠ ((HomQ.id b) ⊠ (HomQ.id c))) ⊚
          ((HomQ.id 0) ⊠ ((HomQ.id b) ⊠ (HomQ.ofD (Diagram.eraseN c)))) := by
        rw [HomQ.tensor_id_left]
    _ = (HomQ.ofD (Diagram.eraseN a)) ⊠ ((HomQ.id b) ⊠ (HomQ.ofD (Diagram.eraseN c))) := by
        rw [HomQ.tensor_comp (by rfl) (by rfl), HomQ.comp_id (by rfl),
          HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.id_comp (by rfl)]
    _ = (((HomQ.id a) ⊠ (HomQ.id b)) ⊠ (HomQ.ofD (Diagram.eraseN c))) ⊚
          (((HomQ.ofD (Diagram.eraseN a)) ⊠ (HomQ.id b)) ⊠ (HomQ.id 0)) := by
        rw [HomQ.tensor_assoc, HomQ.tensor_assoc, HomQ.tensor_comp (by rfl) (by rfl),
          HomQ.id_comp (by rfl), HomQ.tensor_comp (by rfl) (by rfl),
          HomQ.id_comp (by rfl), HomQ.comp_id (by rfl)]
    _ = _ := by rw [HomQ.tensor_id_right]

theorem qcast_rightProj_rightProj (a b c : ℕ) :
    ((qcast (Nat.add_assoc a b c)).comp (qmk (Diagram.rightProj a (b + c)))).comp
        (qmk (Diagram.rightProj b c)) =
      qmk (Diagram.rightProj (a + b) c) := by
  apply HomQ.of_inj
  have he := congrArg HomQ.of (qeraseN_add a b)
  rw [HomQ.of_tensor] at he
  rw [HomQ.of_comp, HomQ.of_comp, HomQ.of_cast]
  change ((HomQ.id ((a + b) + c)) ⊚ (HomQ.ofD (Diagram.rightProj a (b + c)))) ⊚
      (HomQ.ofD (Diagram.rightProj b c)) = HomQ.ofD (Diagram.rightProj (a + b) c)
  rw [HomQ.ofD_rightProj, HomQ.ofD_rightProj, HomQ.ofD_rightProj,
    HomQ.id_comp (by dsimp [HomQ.tensor, HomQ.id, HomQ.ofD, HomQ.of]; omega),
    ← HomQ.id_tensor_id b c,
    ← HomQ.tensor_id_left ((HomQ.ofD (Diagram.eraseN b)) ⊠ (HomQ.id c)),
    HomQ.tensor_comp (by rfl) (by rfl), HomQ.comp_id (by rfl),
    HomQ.tensor_comp (by rfl) (by rfl), HomQ.id_comp (by rfl), HomQ.id_comp (by rfl),
    ← HomQ.tensor_assoc]
  rw [show HomQ.ofD (Diagram.eraseN (a + b)) =
    (HomQ.ofD (Diagram.eraseN a)) ⊠ (HomQ.ofD (Diagram.eraseN b)) from he]

theorem qpair_assoc {k a b c : ℕ}
    (f : DiagramQuot k a) (g : DiagramQuot k b) (h : DiagramQuot k c) :
    (qpair (qpair f g) h).comp (qcast (Nat.add_assoc a b c)) = qpair f (qpair g h) := by
  apply qpair_ext
  · rw [qcomp_assoc, qcast_leftProj, ← qcomp_assoc, qpair_leftProj, qpair_leftProj, qpair_leftProj]
  · apply qpair_ext
    · rw [qpair_rightProj, qpair_leftProj, qcomp_assoc, qcomp_assoc, ← qcomp_assoc (qcast _),
        qcast_rightProj_leftProj, ← qcomp_assoc, qpair_leftProj, qpair_rightProj]
    · rw [qpair_rightProj, qpair_rightProj, qcomp_assoc, qcomp_assoc, ← qcomp_assoc (qcast _),
        qcast_rightProj_rightProj, qpair_rightProj]

theorem qpair_tensor {k n₁ m₁ n₂ m₂ : ℕ}
    (f : DiagramQuot k n₁) (g : DiagramQuot k n₂)
    (u : DiagramQuot n₁ m₁) (v : DiagramQuot n₂ m₂) :
    (qpair f g).comp (u.tensor v) = qpair (f.comp u) (g.comp v) := by
  unfold qpair
  rw [qcomp_assoc, qtensor_comp]

theorem qdup_eq_qpair_id (n : ℕ) :
    qmk (Diagram.dupN n) = qpair (qmk (Diagram.id n)) (qmk (Diagram.id n)) := by
  unfold qpair
  rw [qid_tensor_id, qcomp_id]

end Papers.arxiv_2303_00580
