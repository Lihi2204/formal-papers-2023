module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Haak, "The free Eggert-operad and an
   operadic description of groups", arXiv:2305.01854 (v1), https://arxiv.org/abs/2305.01854v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_01854/README.md.
-/

public import Papers.arxiv_2305_01854.FreeOperadBase
public import Papers.arxiv_2305_01854.FactorOperad

/-!
# Universal Property of the Free Eggert-Operad and Presented Operads

This module proves the universal property of the free Eggert-operad `\mathrm{FREE}_0(X)` and
constructs operads presented by generators and relations `\mathrm{op}\langle X \mid Y \rangle`
under standard Lean axioms, following Subsection 2.3 and Definition 3.5 of Roman Haak,
*"The free Eggert-operad and an operadic description of groups"* (`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.extractHom`, `Papers.arxiv_2305_01854.biindexedHomOfGen`:
  conversion between morphisms of biindexed sets `X → P` and fiberwise operation families
  `∀ x : X.Carrier, P(s_X(x), t_X(x))`.
- `Papers.arxiv_2305_01854.freeGen`, `Papers.arxiv_2305_01854.freeIncl`: canonical generator
  morphisms `[x] = [(0, x, 0)]` and generator inclusion `\mathsf{fr}_{0, X} : X →
  \mathrm{FREE}_0(X)`.
- `Papers.arxiv_2305_01854.evalWordPrefix`, `Papers.arxiv_2305_01854.evalWord`: word-level
  evaluation `\hat{\chi} : \mathrm{Words}_0(X) → O` and its invariance under `WordApprox`.
- `Papers.arxiv_2305_01854.liftFreeOperad`, `Papers.arxiv_2305_01854.freeOperad_hom_ext`,
  `Papers.arxiv_2305_01854.existsUnique_freeOperad_lift`,
  `Papers.arxiv_2305_01854.freeOperadHomEquiv`,
  `Papers.arxiv_2305_01854.liftFreeOperadOfGen`,
  `Papers.arxiv_2305_01854.existsUnique_freeOperad_lift_of_gen`: universal property of
  `\mathrm{FREE}_0(X)`.
- `Papers.arxiv_2305_01854.presentedOperad`, `Papers.arxiv_2305_01854.presentedOperadQuotHom`,
  `Papers.arxiv_2305_01854.presentedGen`, `Papers.arxiv_2305_01854.presentedIncl`,
  `Papers.arxiv_2305_01854.liftPresentedOperad`,
  `Papers.arxiv_2305_01854.existsUnique_presentedOperad_lift`,
  `Papers.arxiv_2305_01854.liftPresentedOperadOfGen`,
  `Papers.arxiv_2305_01854.existsUnique_presentedOperad_lift_of_gen`: operads presented by
  generators and relations `\mathrm{op}\langle X \mid Y \rangle` and their universal property.

## Source correspondence

- Subsection 2.3, Definition 2.16:
  `freeGen`, `freeIncl`, `freePreoperad_id_boxtimes_freeGen_boxtimes_id`.
- Subsection 2.3, Theorem 2.17: `evalWord`,
  `liftFreeOperad`, `liftFreeOperad_map_freeGen`, `liftFreeOperad_spec`,
  `liftFreeOperad_comp_structHom`, `liftFreeOperad_unique`, `freeOperad_hom_ext`,
  `existsUnique_freeOperad_lift`, `freeOperadHomEquiv`, `liftFreeOperadOfGen`.
- Section 3, Definition 3.5: `presentedOperad`,
  `presentedOperadQuotHom`, `presentedGen`, `presentedIncl`, `presentedOperad_congr`,
  `liftPresentedOperad`, `existsUnique_presentedOperad_lift`, `presentedOperad_hom_ext`,
  `liftPresentedOperadOfGen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u v w

/-! ### Generator inclusion and universal property of `FREE_0(X)` -/

/-- Extract the typed morphism `x p_0 ∈ P(s_X(x), t_X(x))` from `p_0 : X → P`. -/
def extractHom {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (p₀ : BiindexedHom X P.toBiindexedSet) (x : X.Carrier) : P.Hom (X.src x) (X.tgt x) :=
  P.castHom (p₀.map_src x) (p₀.map_tgt x) (p₀ x).2.2
theorem extractHom_def {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (p₀ : BiindexedHom X P.toBiindexedSet) (x : X.Carrier) :
    extractHom p₀ x = P.castHom (p₀.map_src x) (p₀.map_tgt x) (p₀ x).2.2 := rfl
@[simp] theorem biiMk_extractHom {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (p₀ : BiindexedHom X P.toBiindexedSet) (x : X.Carrier) : P.biiMk (extractHom p₀ x) = p₀ x :=
  (P.biiMk_eq_iff).mpr ⟨(p₀.map_src x).symm, (p₀.map_tgt x).symm, P.castHom_heq _ _ _⟩
theorem biindexedHom_ext_of_extractHom {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    {p₁ p₂ : BiindexedHom X P.toBiindexedSet}
    (h : ∀ x : X.Carrier, extractHom p₁ x = extractHom p₂ x) : p₁ = p₂ := by
  ext x; rw [← biiMk_extractHom p₁ x, ← biiMk_extractHom p₂ x, h x]
@[simp] theorem extractHom_seq_preoperadHom {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    {Q : Preoperad.{w}} (p₀ : BiindexedHom X P.toBiindexedSet) (φ : PreoperadHom P Q)
    (x : X.Carrier) : extractHom (p₀.seq φ.toBiindexedHom) x = φ.map (extractHom p₀ x) := by
  apply (Q.biiMk_inj).mp
  rw [biiMk_extractHom, BiindexedHom.seq_apply, ← biiMk_extractHom p₀ x,
    PreoperadHom.toBiindexedHom_biiMk]

/-- Assemble a fiberwise family `g : ∀ x : X.Carrier, P(s_X(x), t_X(x))` into `X → P`. -/
def biindexedHomOfGen {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (g : ∀ x : X.Carrier, P.Hom (X.src x) (X.tgt x)) : BiindexedHom X P.toBiindexedSet where
  toFun x := P.biiMk (g x)
  map_src _ := rfl
  map_tgt _ := rfl
theorem biindexedHomOfGen_def {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (g : ∀ x : X.Carrier, P.Hom (X.src x) (X.tgt x)) :
    biindexedHomOfGen g = ⟨fun x ↦ P.biiMk (g x), fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem biindexedHomOfGen_apply {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (g : ∀ x : X.Carrier, P.Hom (X.src x) (X.tgt x)) (x : X.Carrier) :
    biindexedHomOfGen g x = P.biiMk (g x) := rfl
@[simp] theorem extractHom_biindexedHomOfGen {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (g : ∀ x : X.Carrier, P.Hom (X.src x) (X.tgt x)) (x : X.Carrier) :
    extractHom (biindexedHomOfGen g) x = g x := rfl
@[simp] theorem biindexedHomOfGen_extractHom {X : BiindexedSet.{u}} {P : Preoperad.{v}}
    (p₀ : BiindexedHom X P.toBiindexedSet) : biindexedHomOfGen (extractHom p₀) = p₀ := by
  ext x; exact biiMk_extractHom p₀ x

/-- Canonical generator morphism `[x] = [(0, x, 0)] ∈ \mathrm{FREE}_0^{\mathrm{pre}}(X)(s_X(x),
t_X(x))` associated to `x ∈ X`. -/
def freeGen {X : BiindexedSet.{u}} (x : X.Carrier) : FreePreHom X (X.src x) (X.tgt x) :=
  (Word.ofGen 0 x 0).toFreePreAt (by simp) (by simp)
theorem freeGen_def {X : BiindexedSet.{u}} (x : X.Carrier) :
    freeGen x = (Word.ofGen 0 x 0).toFreePreAt (by simp) (by simp) := rfl
/-- Two-sided identity padding of `freeGen x` yields the generator word class `[(l, x, r)]`. -/
theorem freePreoperad_id_boxtimes_freeGen_boxtimes_id {X : BiindexedSet.{u}}
    (l : ℕ) (x : X.Carrier) (r : ℕ) :
    (freePreoperad X).boxtimes
      ((freePreoperad X).boxtimes ((freePreoperad X).id l) (freeGen x))
      ((freePreoperad X).id r) = (Word.ofGen l x r).toFreePreAt rfl rfl :=
  freePreoperad_id_boxtimes_ofGen_boxtimes_id l x r

/-- Canonical inclusion `\mathsf{fr}_{0, X} : X → \mathrm{FREE}_0(X)` of biindexed sets sending
`x` to `[(0, x, 0)]`. -/
def freeIncl (X : BiindexedSet.{u}) : BiindexedHom X (freeOperad X).toBiindexedSet where
  toFun x := (freeOperad X).preoperad.biiMk (freeGen x)
  map_src _ := rfl
  map_tgt _ := rfl
theorem freeIncl_def (X : BiindexedSet.{u}) :
    freeIncl X =
      ⟨fun x ↦ (freeOperad X).preoperad.biiMk (freeGen x), fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem freeIncl_apply (X : BiindexedSet.{u}) (x : X.Carrier) :
    freeIncl X x = (freeOperad X).preoperad.biiMk (freeGen x) := rfl

private lemma biiMk_castHom {P : Preoperad.{v}} {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (x : P.Hom m n) : P.biiMk (P.castHom hm hn x) = P.biiMk x := by subst hm hn; rfl
private lemma biiMk_comp_castHom {P : Preoperad.{v}} {m n n' o : ℕ}
    (f : P.Hom m n) (g : P.Hom n' o) (h : n = n') :
    P.biiMk (P.comp f (P.castHom h.symm rfl g)) = P.biiComp (P.biiMk f) (P.biiMk g) := by
  subst h; exact (P.biiComp_biiMk f g).symm
private lemma toBiindexedHom_biiComp {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (φ : PreoperadHom P Q) (a b : P.toBiindexedSet.Carrier)
    (h : P.toBiindexedSet.tgt a = P.toBiindexedSet.src b) :
    φ.toBiindexedHom (P.biiComp a b) = Q.biiComp (φ.toBiindexedHom a) (φ.toBiindexedHom b) := by
  rcases a with ⟨m, n, f⟩; rcases b with ⟨n', o, g⟩; have hn : n = n' := h; subst hn
  change φ.toBiindexedHom (P.biiComp (P.biiMk f) (P.biiMk g)) =
    Q.biiComp (φ.toBiindexedHom (P.biiMk f)) (φ.toBiindexedHom (P.biiMk g)); simp

/-- Auxiliary prefix evaluation of a word `w` up to position `j ≤ w.length`. -/
def evalWordPrefix {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) :
    (j : ℕ) → (hj : j ≤ w.length) →
      O.preoperad.Hom w.src (map0Op.toBiindexedSet.tgt (w.oddMap ⟨j, Nat.lt_succ_of_le hj⟩))
  | 0, _ => O.structHom.map (w.oddHom 0)
  | j + 1, hj =>
    let i : Fin w.length := ⟨j, hj⟩
    let prev := evalWordPrefix p₀ w j (Nat.le_of_lt hj)
    let gen := O.preoperad.boxtimes
      (O.preoperad.boxtimes (O.preoperad.id (w.evenGen i).1)
        (extractHom p₀ (w.evenGen i).2.1))
      (O.preoperad.id (w.evenGen i).2.2)
    let nxt := O.structHom.map (w.oddHom i.succ)
    O.preoperad.comp prev
      (O.preoperad.castHom (w.odd_tgt_eq i).symm rfl
        (O.preoperad.comp gen (O.preoperad.castHom (w.even_tgt_eq i).symm rfl nxt)))

/-- Word-level evaluation `\hat{\chi} : \mathrm{Words}_0(X) → P_0` induced by a morphism of
biindexed sets `p_0 : X → O`. -/
def evalWord {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) : O.preoperad.Hom w.src w.tgt :=
  evalWordPrefix p₀ w w.length le_rfl
theorem evalWord_def {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) :
    evalWord p₀ w = evalWordPrefix p₀ w w.length le_rfl := rfl
@[simp] theorem evalWord_ofMap {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {m n : ℕ} (f : map0Op.Hom m n) :
    evalWord p₀ (Word.ofMap f) = O.structHom.map f := rfl
@[simp] theorem evalWord_id {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (m : ℕ) :
    evalWord p₀ (Word.id X m) = O.preoperad.id m := O.structHom.map_id m

private def genEvalBii {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (g : ℕ × X.Carrier × ℕ) : O.toBiindexedSet.Carrier :=
  O.preoperad.biiMk (O.preoperad.boxtimes
    (O.preoperad.boxtimes (O.preoperad.id g.1) (extractHom p₀ g.2.1)) (O.preoperad.id g.2.2))

private lemma biiMk_evalWordPrefix_zero {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) (hj : 0 ≤ w.length) :
    O.preoperad.biiMk (evalWordPrefix p₀ w 0 hj) = O.structHom.toBiindexedHom (w.oddMap 0) := by
  change O.preoperad.biiMk (O.structHom.map (w.oddHom 0)) = _
  rw [← PreoperadHom.toBiindexedHom_biiMk, Word.biiMk_oddHom]

private lemma biiMk_evalWordPrefix_succ {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) (j : ℕ) (hj : j + 1 ≤ w.length) :
    O.preoperad.biiMk (evalWordPrefix p₀ w (j + 1) hj) =
      O.preoperad.biiComp (O.preoperad.biiMk (evalWordPrefix p₀ w j (Nat.le_of_lt hj)))
        (O.preoperad.biiComp (genEvalBii p₀ (w.evenGen ⟨j, hj⟩))
          (O.structHom.toBiindexedHom (w.oddMap ⟨j + 1, Nat.succ_lt_succ hj⟩))) := by
  dsimp only [evalWordPrefix]
  rw [biiMk_comp_castHom _ _ (w.odd_tgt_eq ⟨j, hj⟩),
    biiMk_comp_castHom _ _ (w.even_tgt_eq ⟨j, hj⟩),
    ← PreoperadHom.toBiindexedHom_biiMk, Word.biiMk_oddHom]
  rfl

private lemma biiMk_evalWordPrefix_congr {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {w₁ w₂ : Word X} (j : ℕ)
    (hj₁ : j ≤ w₁.length) (hj₂ : j ≤ w₂.length)
    (hOdd : ∀ r (hr : r ≤ j),
      w₁.oddMap ⟨r, Nat.lt_succ_of_le (hr.trans hj₁)⟩ =
        w₂.oddMap ⟨r, Nat.lt_succ_of_le (hr.trans hj₂)⟩)
    (hEven : ∀ r (hr : r < j),
      w₁.evenGen ⟨r, Nat.lt_of_lt_of_le hr hj₁⟩ =
        w₂.evenGen ⟨r, Nat.lt_of_lt_of_le hr hj₂⟩) :
    O.preoperad.biiMk (evalWordPrefix p₀ w₁ j hj₁) =
      O.preoperad.biiMk (evalWordPrefix p₀ w₂ j hj₂) := by
  induction j with
  | zero =>
    rw [biiMk_evalWordPrefix_zero, biiMk_evalWordPrefix_zero]
    exact congrArg O.structHom.toBiindexedHom (hOdd 0 le_rfl)
  | succ j ih =>
    rw [biiMk_evalWordPrefix_succ, biiMk_evalWordPrefix_succ,
      ih (Nat.le_of_lt hj₁) (Nat.le_of_lt hj₂)
        (fun r hr ↦ hOdd r (Nat.le_succ_of_le hr)) (fun r hr ↦ hEven r (Nat.lt_succ_of_lt hr)),
      hEven j (Nat.lt_succ_self j), hOdd (j + 1) le_rfl]

private def snocWord {X : BiindexedSet.{u}} (u : Word X) (l : ℕ) (x : X.Carrier) (r : ℕ)
    {n : ℕ} (f : map0Op.Hom (l + X.tgt x + r) n) (hu : u.tgt = l + X.src x + r) : Word X where
  length := u.length + 1
  oddMap i := if h : i.val < u.length + 1 then u.oddMap ⟨i.val, h⟩ else map0Op.biiMk f
  evenGen i := if h : i.val < u.length then u.evenGen ⟨i.val, h⟩ else (l, x, r)
  odd_tgt_eq i := by
    dsimp only [Fin.val_castSucc]; split_ifs with h1 h2
    · exact u.odd_tgt_eq ⟨i.val, h2⟩
    · have hi : (⟨i.val, h1⟩ : Fin (u.length + 1)) = Fin.last u.length := by ext; simp; omega
      rw [hi]; exact hu
    · omega
    · omega
  even_tgt_eq i := by
    dsimp only [Fin.val_succ]; split_ifs with h1 h2
    · exact u.even_tgt_eq ⟨i.val, h1⟩
    · omega
    · omega
    · rfl

private lemma snocWord_stdPrefix {X : BiindexedSet.{u}} (u : Word X) (l : ℕ) (x : X.Carrier)
    (r : ℕ) {n : ℕ} (f : map0Op.Hom (l + X.tgt x + r) n) (hu : u.tgt = l + X.src x + r) :
    ∀ (j : ℕ) (hj : j ≤ u.length),
      (snocWord u l x r f hu).stdPrefix ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩ =
        u.stdPrefix ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, _ => by
    change (snocWord u l x r f hu).stdPrefix 0 = u.stdPrefix 0
    rw [Word.stdPrefix_zero, Word.stdPrefix_zero]
    have h0 : (snocWord u l x r f hu).oddMap 0 = u.oddMap 0 := by simp [snocWord]
    exact congrArg (fun a : map0Op.toBiindexedSet.Carrier ↦ (Word.ofMap a.2.2 : Word X)) h0
  | j + 1, hj => by
    let w' := snocWord u l x r f hu
    let i' : Fin w'.length := ⟨j, Nat.lt_succ_of_lt hj⟩
    let i : Fin u.length := ⟨j, hj⟩
    change w'.stdPrefix i'.succ = u.stdPrefix i.succ
    rw [Word.stdPrefix_succ w' i' (by simp [w'.even_tgt_eq i']) (by simp [w'.odd_tgt_eq i']),
      Word.stdPrefix_succ u i (by simp [u.even_tgt_eq i]) (by simp [u.odd_tgt_eq i])]
    have hGen : w'.genStep i' = u.genStep i := by
      have he : w'.evenGen i' = u.evenGen i := by
        dsimp [w', snocWord, i']; split_ifs <;> first | omega | rfl
      exact congrArg (fun g : ℕ × X.Carrier × ℕ ↦ Word.ofGen g.1 g.2.1 g.2.2) he
    have hMap : w'.mapStep i'.succ = u.mapStep i.succ := by
      have ho : w'.oddMap i'.succ = u.oddMap i.succ := by
        dsimp [w', snocWord, i']; split_ifs <;> first | omega | rfl
      exact congrArg (fun a : map0Op.toBiindexedSet.Carrier ↦ (Word.ofMap a.2.2 : Word X)) ho
    exact Word.comp_congr (snocWord_stdPrefix u l x r f hu j (Nat.le_of_lt hj))
      (Word.comp_congr hGen hMap _ _) _ _

private lemma snocWord_eq_comp {X : BiindexedSet.{u}} (u : Word X) (l : ℕ) (x : X.Carrier)
    (r : ℕ) {n : ℕ} (f : map0Op.Hom (l + X.tgt x + r) n)
    (hvf : (Word.ofGen l x r).tgt = (Word.ofMap (X := X) f).src)
    (huv : u.tgt = ((Word.ofGen l x r).comp (Word.ofMap f) hvf).src) :
    snocWord u l x r f (by simpa using huv) =
      u.comp ((Word.ofGen l x r).comp (Word.ofMap f) hvf) huv := by
  let hu : u.tgt = l + X.src x + r := by simpa using huv
  change snocWord u l x r f hu = _
  set w' := snocWord u l x r f hu
  let i' : Fin w'.length := ⟨u.length, Nat.lt_succ_self _⟩
  have hlast : Fin.last w'.length = i'.succ := Fin.ext rfl
  conv_lhs => rw [← Word.stdPrefix_last w', hlast]
  rw [Word.stdPrefix_succ w' i' (by simp [w'.even_tgt_eq i']) (by simp [w'.odd_tgt_eq i'])]
  have hPref : w'.stdPrefix i'.castSucc = u :=
    (snocWord_stdPrefix u l x r f hu u.length le_rfl).trans (Word.stdPrefix_last u)
  have hGen : w'.genStep i' = Word.ofGen l x r := by
    have he : w'.evenGen i' = (l, x, r) := by
      dsimp [w', snocWord, i']; split_ifs <;> first | omega | rfl
    exact congrArg (fun g : ℕ × X.Carrier × ℕ ↦ Word.ofGen g.1 g.2.1 g.2.2) he
  have hMap : w'.mapStep i'.succ = Word.ofMap f := by
    have ho : w'.oddMap i'.succ = map0Op.biiMk f := by
      dsimp [w', snocWord, i']; split_ifs <;> first | omega | rfl
    exact congrArg (fun a : map0Op.toBiindexedSet.Carrier ↦ (Word.ofMap a.2.2 : Word X)) ho
  exact Word.comp_congr hPref (Word.comp_congr hGen hMap _ _) _ _

private lemma biiMk_evalWord_snoc {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (u : Word X) (l : ℕ) (x : X.Carrier) (r : ℕ)
    {n : ℕ} (f : map0Op.Hom (l + X.tgt x + r) n)
    (hvf : (Word.ofGen l x r).tgt = (Word.ofMap (X := X) f).src)
    (huv : u.tgt = ((Word.ofGen l x r).comp (Word.ofMap f) hvf).src) :
    O.preoperad.biiMk (evalWord p₀ (u.comp ((Word.ofGen l x r).comp (Word.ofMap f) hvf) huv)) =
      O.preoperad.biiComp (O.preoperad.biiMk (evalWord p₀ u))
        (O.preoperad.biiComp (genEvalBii p₀ (l, x, r))
          (O.preoperad.biiMk (O.structHom.map f))) := by
  rw [← snocWord_eq_comp u l x r f hvf huv]
  let hu : u.tgt = l + X.src x + r := by simpa using huv
  set w' := snocWord u l x r f hu
  have hsucc : O.preoperad.biiMk (evalWord p₀ w') =
      O.preoperad.biiComp (O.preoperad.biiMk (evalWordPrefix p₀ w' u.length (Nat.le_succ _)))
        (O.preoperad.biiComp (genEvalBii p₀ (w'.evenGen ⟨u.length, Nat.lt_succ_self _⟩))
          (O.structHom.toBiindexedHom (w'.oddMap ⟨u.length + 1, Nat.lt_succ_self _⟩))) :=
    biiMk_evalWordPrefix_succ p₀ w' u.length le_rfl
  rw [hsucc]
  have hPref : O.preoperad.biiMk (evalWordPrefix p₀ w' u.length (Nat.le_succ _)) =
      O.preoperad.biiMk (evalWord p₀ u) :=
    biiMk_evalWordPrefix_congr p₀ u.length (Nat.le_succ _) le_rfl
      (fun k hk ↦ by simp [w', snocWord, Nat.lt_succ_of_le hk])
      (fun k hk ↦ by simp [w', snocWord, hk])
  have hEven : w'.evenGen ⟨u.length, Nat.lt_succ_self _⟩ = (l, x, r) := by simp [w', snocWord]
  have hOdd : w'.oddMap ⟨u.length + 1, Nat.lt_succ_self _⟩ = map0Op.biiMk f := by
    simp [w', snocWord]
  rw [hPref, hEven, hOdd, PreoperadHom.toBiindexedHom_biiMk]

private lemma biiMk_evalWord_ofMap {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {m n : ℕ} (f : map0Op.Hom m n) :
    O.preoperad.biiMk (evalWord p₀ (Word.ofMap f)) = O.preoperad.biiMk (O.structHom.map f) := rfl

private lemma biiMk_evalWord_id {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (m : ℕ) :
    O.preoperad.biiMk (evalWord p₀ (Word.id X m)) = O.preoperad.biiMk (O.preoperad.id m) := by
  change O.preoperad.biiMk (O.structHom.map (map0Op.id m)) = O.preoperad.biiMk (O.preoperad.id m)
  rw [O.structHom.map_id m]

/-- Evaluation of `\hat{\chi}` on a generator word `(l, x, r)` equals
`\mathrm{id}_l ⊠ x p_0 ⊠ \mathrm{id}_r`. -/
@[simp] theorem evalWord_ofGen {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (l : ℕ) (x : X.Carrier) (r : ℕ) :
    evalWord p₀ (Word.ofGen l x r) =
      O.preoperad.boxtimes
        (O.preoperad.boxtimes (O.preoperad.id l) (extractHom p₀ x)) (O.preoperad.id r) := by
  apply (O.preoperad.biiMk_inj).mp
  have hdecomp : (Word.ofGen l x r : Word X) =
      (Word.id X (l + X.src x + r)).comp
        ((Word.ofGen l x r).comp (Word.ofMap (map0Op.id (l + X.tgt x + r))) (by simp))
        (by simp) :=
    ((Word.comp_congr rfl (Word.comp_id (Word.ofGen l x r) (by simp)) (by simp) (by simp)).trans
      (Word.id_comp (Word.ofGen l x r) (by simp))).symm
  conv_lhs => rw [hdecomp]
  rw [biiMk_evalWord_snoc, biiMk_evalWord_id, O.structHom.map_id,
    O.preoperad.biiComp_id_right (genEvalBii p₀ (l, x, r)) (l + X.tgt x + r) rfl,
    O.preoperad.biiComp_id_left (l + X.src x + r) (genEvalBii p₀ (l, x, r)) rfl]
  rfl

private lemma biiMk_evalWord_congr {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {w₁ w₂ : Word X} (h : w₁ = w₂) :
    O.preoperad.biiMk (evalWord p₀ w₁) = O.preoperad.biiMk (evalWord p₀ w₂) := by
  subst h; rfl

private lemma biiMk_evalWord_comp_ofMap {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (u : Word X) {m n : ℕ} (f : map0Op.Hom m n)
    (huf : u.tgt = (Word.ofMap (X := X) f).src) :
    O.preoperad.biiMk (evalWord p₀ (u.comp (Word.ofMap f) huf)) =
      O.preoperad.biiComp (O.preoperad.biiMk (evalWord p₀ u))
        (O.preoperad.biiMk (O.structHom.map f)) := by
  have hm : m = u.tgt := (Word.src_ofMap f).symm.trans huf.symm
  subst hm
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · obtain ⟨g, hg⟩ := (Word.length_zero_iff u).mp h0
    have hcomp : u.comp (Word.ofMap f) huf = Word.ofMap (map0Op.comp g f) :=
      (Word.comp_congr hg rfl huf rfl).trans (Word.comp_ofMap_ofMap g f rfl)
    rw [hcomp, biiMk_evalWord_ofMap, O.structHom.map_comp, ← O.preoperad.biiComp_biiMk]
    congr 1; exact (biiMk_evalWord_congr p₀ hg).symm
  · obtain ⟨u₀, l, x, r, g, hvg, hu₀, _, _, hu₀_tgt, hdecomp⟩ :=
      Word.snoc_decomp u (Nat.succ_pred_eq_of_pos hpos).symm
    have h_assoc : u.comp (Word.ofMap f) huf =
        u₀.comp ((Word.ofGen l x r).comp (Word.ofMap (map0Op.comp g f)) (by simp))
          (by simp [hu₀_tgt]) := by
      refine (Word.comp_congr hdecomp rfl huf (by simp)).trans ?_
      refine (Word.comp_assoc _ _ _ hu₀ (by simp) (by simp) (by simp [hu₀_tgt])).trans
        (Word.comp_congr rfl ?_ _ _)
      exact (Word.comp_assoc _ _ _ hvg (by simp) (by simp) (by simp)).trans
        (Word.comp_congr rfl (Word.comp_ofMap_ofMap g f rfl) _ _)
    have h_u : O.preoperad.biiMk (evalWord p₀ u) =
        O.preoperad.biiComp (O.preoperad.biiMk (evalWord p₀ u₀))
          (O.preoperad.biiComp (genEvalBii p₀ (l, x, r))
            (O.preoperad.biiMk (O.structHom.map g))) :=
      (biiMk_evalWord_congr p₀ hdecomp).trans (biiMk_evalWord_snoc p₀ u₀ l x r g hvg hu₀)
    have h1 : O.preoperad.biiComp (genEvalBii p₀ (l, x, r))
          (O.preoperad.biiMk (O.structHom.map (map0Op.comp g f))) =
        O.preoperad.biiComp
          (O.preoperad.biiComp (genEvalBii p₀ (l, x, r)) (O.preoperad.biiMk (O.structHom.map g)))
          (O.preoperad.biiMk (O.structHom.map f)) := by
      rw [O.structHom.map_comp, ← O.preoperad.biiComp_biiMk]
      exact (O.preoperad.biiComp_assoc (genEvalBii p₀ (l, x, r)) _ _ rfl rfl).symm
    have hsrc : O.preoperad.toBiindexedSet.src
        (O.preoperad.biiComp (genEvalBii p₀ (l, x, r)) (O.preoperad.biiMk (O.structHom.map g))) =
        l + X.src x + r := by
      change (O.preoperad.biiComp (O.preoperad.biiMk _) (O.preoperad.biiMk _)).1 = _
      rw [O.preoperad.biiComp_biiMk]; rfl
    have htg : O.preoperad.toBiindexedSet.tgt
        (O.preoperad.biiComp (genEvalBii p₀ (l, x, r)) (O.preoperad.biiMk (O.structHom.map g))) =
        u.tgt := by
      change (O.preoperad.biiComp (O.preoperad.biiMk _) (O.preoperad.biiMk _)).2.1 = _
      rw [O.preoperad.biiComp_biiMk]; rfl
    rw [h_assoc, biiMk_evalWord_snoc, h_u, h1]
    exact (O.preoperad.biiComp_assoc (O.preoperad.biiMk (evalWord p₀ u₀))
      (O.preoperad.biiComp (genEvalBii p₀ (l, x, r)) (O.preoperad.biiMk (O.structHom.map g)))
      (O.preoperad.biiMk (O.structHom.map f)) (hu₀_tgt.trans hsrc.symm) htg).symm

/-- Functoriality of `\hat{\chi}` over word composition on the total biindexed carrier. -/
theorem biiMk_evalWord_comp {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (u v : Word X) (huv : u.tgt = v.src) :
    O.preoperad.biiMk (evalWord p₀ (u.comp v huv)) =
      O.preoperad.biiComp (O.preoperad.biiMk (evalWord p₀ u))
        (O.preoperad.biiMk (evalWord p₀ v)) := by
  refine Word.snoc_induction
    (P := fun v ↦ ∀ (u : Word X) (huv : u.tgt = v.src),
      O.preoperad.biiMk (evalWord p₀ (u.comp v huv)) =
        O.preoperad.biiComp (O.preoperad.biiMk (evalWord p₀ u))
          (O.preoperad.biiMk (evalWord p₀ v)))
    (fun f u huv ↦ (biiMk_evalWord_comp_ofMap p₀ u f huv).trans
      (congrArg _ (biiMk_evalWord_ofMap p₀ f).symm))
    (fun v₀ l x r _ f hvf hv₀ ih u huv ↦ ?_) v u huv
  have huv₀ : u.tgt = v₀.src := huv.trans (Word.src_comp v₀ _ hv₀)
  have hassoc : u.comp (v₀.comp ((Word.ofGen l x r).comp (Word.ofMap f) hvf) hv₀) huv =
      (u.comp v₀ huv₀).comp ((Word.ofGen l x r).comp (Word.ofMap f) hvf) (by simp [hv₀]) :=
    (Word.comp_assoc u v₀ _ huv₀ hv₀ (by simp [hv₀]) huv).symm
  rw [hassoc, biiMk_evalWord_snoc, ih u huv₀, biiMk_evalWord_snoc]
  have hv₀_tgt : v₀.tgt = l + X.src x + r := by simpa using hv₀
  have hmid : O.preoperad.toBiindexedSet.src
      (O.preoperad.biiComp (genEvalBii p₀ (l, x, r)) (O.preoperad.biiMk (O.structHom.map f))) =
      l + X.src x + r := by
    change (O.preoperad.biiComp (O.preoperad.biiMk _) (O.preoperad.biiMk _)).1 = _
    rw [O.preoperad.biiComp_biiMk]; rfl
  exact O.preoperad.biiComp_assoc _ _ _ huv₀ (hv₀_tgt.trans hmid.symm)

/-- Typed functoriality of `\hat{\chi}` over word composition `u · v`. -/
theorem evalWord_comp {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (u v : Word X) (huv : u.tgt = v.src) :
    evalWord p₀ (u.comp v huv) =
      O.preoperad.castHom (Word.src_comp u v huv).symm (Word.tgt_comp u v huv).symm
        (O.preoperad.comp (evalWord p₀ u) (O.preoperad.castHom huv.symm rfl (evalWord p₀ v))) := by
  apply (O.preoperad.biiMk_inj).mp
  rw [biiMk_evalWord_comp, biiMk_castHom, biiMk_comp_castHom _ _ huv]

private lemma biiMk_evalWord_shiftBoth {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (q : ℕ) (w : Word X) (p : ℕ) :
    O.preoperad.biiMk (evalWord p₀ (Word.shiftBoth q w p)) =
      O.preoperad.biiMk (O.preoperad.id q) * O.preoperad.biiMk (evalWord p₀ w) *
        O.preoperad.biiMk (O.preoperad.id p) := by
  refine Word.gen_comp_induction
    (P := fun w ↦ O.preoperad.biiMk (evalWord p₀ (Word.shiftBoth q w p)) =
      O.preoperad.biiMk (O.preoperad.id q) * O.preoperad.biiMk (evalWord p₀ w) *
        O.preoperad.biiMk (O.preoperad.id p))
    (fun f ↦ ?_) (fun l x r ↦ ?_) (fun u v huv ihu ihv ↦ ?_) w
  · rw [Word.shiftBoth_ofMap, biiMk_evalWord_ofMap, biiMk_evalWord_ofMap, O.structHom.map_boxtimes,
      O.structHom.map_boxtimes, O.structHom.map_id, O.structHom.map_id]; rfl
  · rw [Word.shiftBoth_ofGen, evalWord_ofGen, evalWord_ofGen]
    have hL : O.preoperad.biiMk (O.preoperad.boxtimes
          (O.preoperad.boxtimes (O.preoperad.id (q + l)) (extractHom p₀ x))
          (O.preoperad.id (r + p))) =
        O.preoperad.biiMk (O.preoperad.id (q + l)) *
          O.preoperad.biiMk (extractHom p₀ x) * O.preoperad.biiMk (O.preoperad.id (r + p)) := rfl
    have hR : O.preoperad.biiMk (O.preoperad.boxtimes
          (O.preoperad.boxtimes (O.preoperad.id l) (extractHom p₀ x)) (O.preoperad.id r)) =
        O.preoperad.biiMk (O.preoperad.id l) *
          O.preoperad.biiMk (extractHom p₀ x) * O.preoperad.biiMk (O.preoperad.id r) := rfl
    have hMid : O.preoperad.biiMk (O.preoperad.id (q + l)) *
          O.preoperad.biiMk (extractHom p₀ x) * O.preoperad.biiMk (O.preoperad.id (r + p)) =
        O.preoperad.biiMk (O.preoperad.id q) *
          (O.preoperad.biiMk (O.preoperad.id l) * O.preoperad.biiMk (extractHom p₀ x) *
            O.preoperad.biiMk (O.preoperad.id r)) * O.preoperad.biiMk (O.preoperad.id p) := by
      rw [← O.preoperad.biiMk_id_mul_biiMk_id q l, ← O.preoperad.biiMk_id_mul_biiMk_id r p]
      simp only [mul_assoc]
    exact hL.trans (hMid.trans (congrArg (fun a ↦ O.preoperad.biiMk (O.preoperad.id q) * a *
      O.preoperad.biiMk (O.preoperad.id p)) hR.symm))
  · rw [← Word.shiftBoth_comp q u v p huv (by simp [huv]), biiMk_evalWord_comp, ihu, ihv]
    have hq : O.preoperad.biiMk (O.preoperad.id q) =
        O.preoperad.biiComp (O.preoperad.biiMk (O.preoperad.id q))
          (O.preoperad.biiMk (O.preoperad.id q)) := by simp
    have hp : O.preoperad.biiMk (O.preoperad.id p) =
        O.preoperad.biiComp (O.preoperad.biiMk (O.preoperad.id p))
          (O.preoperad.biiMk (O.preoperad.id p)) := by simp
    have h1 := O.preoperad.biiComp_mul
      (O.preoperad.biiMk (O.preoperad.id q) * O.preoperad.biiMk (evalWord p₀ u))
      (O.preoperad.biiMk (O.preoperad.id q) * O.preoperad.biiMk (evalWord p₀ v))
      (O.preoperad.biiMk (O.preoperad.id p)) (O.preoperad.biiMk (O.preoperad.id p))
      (by simp [huv]) rfl
    have h2 := O.preoperad.biiComp_mul
      (O.preoperad.biiMk (O.preoperad.id q)) (O.preoperad.biiMk (O.preoperad.id q))
      (O.preoperad.biiMk (evalWord p₀ u)) (O.preoperad.biiMk (evalWord p₀ v)) rfl huv
    rw [h1, h2, ← hq, ← hp, ← biiMk_evalWord_comp p₀ u v huv]

private lemma biiMk_evalWord_shiftLeft {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (q : ℕ) (w : Word X) :
    O.preoperad.biiMk (evalWord p₀ (Word.shiftLeft q w)) =
      O.preoperad.biiMk (O.preoperad.boxtimes (O.preoperad.id q) (evalWord p₀ w)) := by
  rw [← Word.shiftBoth_zero_right q w, biiMk_evalWord_shiftBoth,
    ← O.preoperad.one_toBiindexedSet_eq, mul_one, O.preoperad.mul_biiMk]

private lemma biiMk_evalWord_shiftRight {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) (p : ℕ) :
    O.preoperad.biiMk (evalWord p₀ (w.shiftRight p)) =
      O.preoperad.biiMk (O.preoperad.boxtimes (evalWord p₀ w) (O.preoperad.id p)) := by
  rw [← Word.shiftBoth_zero_left w p, biiMk_evalWord_shiftBoth,
    ← O.preoperad.one_toBiindexedSet_eq, one_mul, O.preoperad.mul_biiMk]

/-- Two-sided shift compatibility `(q ◁ w ▷ p) \hat{\chi} = \mathrm{id}_q ⊠ w \hat{\chi} ⊠
\mathrm{id}_p` for word evaluation. -/
theorem evalWord_shiftBoth {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (q : ℕ) (w : Word X) (p : ℕ) :
    evalWord p₀ (Word.shiftBoth q w p) =
      O.preoperad.boxtimes
        (O.preoperad.boxtimes (O.preoperad.id q) (evalWord p₀ w)) (O.preoperad.id p) :=
  (O.preoperad.biiMk_inj).mp (biiMk_evalWord_shiftBoth p₀ q w p)

/-- Left shift compatibility `(q ◁ w) \hat{\chi} = \mathrm{id}_q ⊠ w \hat{\chi}`. -/
@[simp] theorem evalWord_shiftLeft {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (q : ℕ) (w : Word X) :
    evalWord p₀ (Word.shiftLeft q w) =
      O.preoperad.boxtimes (O.preoperad.id q) (evalWord p₀ w) :=
  (O.preoperad.biiMk_inj).mp (biiMk_evalWord_shiftLeft p₀ q w)

/-- Right shift compatibility `(w ▷ p) \hat{\chi} = w \hat{\chi} ⊠ \mathrm{id}_p`. -/
@[simp] theorem evalWord_shiftRight {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) (p : ℕ) :
    evalWord p₀ (w.shiftRight p) =
      O.preoperad.boxtimes (evalWord p₀ w) (O.preoperad.id p) :=
  (O.preoperad.biiMk_inj).mp (biiMk_evalWord_shiftRight p₀ w p)

private lemma biiMk_evalWord_tensorPow {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (a : ℕ) (w : Word X) :
    O.preoperad.biiMk (evalWord p₀ (Word.tensorPow a w)) =
      O.preoperad.biiMk (O.preoperad.tensorPow a (evalWord p₀ w)) := by
  induction a with
  | zero => rw [Word.tensorPow_zero, Preoperad.tensorPow_zero, biiMk_evalWord_id]
  | succ a ih =>
    rw [Word.tensorPow_succ, biiMk_evalWord_comp, biiMk_evalWord_shiftRight,
      biiMk_evalWord_shiftLeft, ← O.preoperad.mul_biiMk, ih, O.preoperad.mul_biiMk,
      Word.tgt_tensorPow, O.preoperad.biiComp_biiMk, O.preoperad.comp_boxtimes_id_id_boxtimes,
      O.preoperad.tensorPow_succ]

/-- Monoidal power compatibility `w^{\boxtimes a} \hat{\chi} = (w \hat{\chi})^{\boxtimes a}` for
word evaluation. -/
theorem evalWord_tensorPow {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (a : ℕ) (w : Word X) :
    evalWord p₀ (Word.tensorPow a w) =
      O.preoperad.castHom (Word.src_tensorPow a w).symm (Word.tgt_tensorPow a w).symm
        (O.preoperad.tensorPow a (evalWord p₀ w)) := by
  apply (O.preoperad.biiMk_inj).mp; rw [biiMk_evalWord_tensorPow, biiMk_castHom]

private lemma biiMk_evalWord_eq_of_sim {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {w w' : Word X} (h : WordSim w w') :
    O.preoperad.biiMk (evalWord p₀ w) = O.preoperad.biiMk (evalWord p₀ w') := by
  rcases wordSim_iff.mp h with h1 | h2 | h3 | h4
  · obtain ⟨v, v', _, _, rfl, rfl⟩ := wordSim1_iff.mp h1
    rw [biiMk_evalWord_comp, biiMk_evalWord_comp, biiMk_evalWord_shiftRight,
      biiMk_evalWord_shiftLeft, biiMk_evalWord_shiftLeft, biiMk_evalWord_shiftRight,
      O.preoperad.biiComp_biiMk, O.preoperad.biiComp_biiMk,
      O.preoperad.comp_boxtimes_id_id_boxtimes, O.preoperad.comp_id_boxtimes_boxtimes_id]
  · obtain ⟨a, q, p, v, _, rfl, rfl⟩ := wordSim2_iff.mp h2
    rw [biiMk_evalWord_shiftBoth, biiMk_evalWord_shiftBoth]; congr 2
    rw [biiMk_evalWord_comp, biiMk_evalWord_comp, biiMk_evalWord_ofMap, biiMk_evalWord_shiftRight,
      biiMk_evalWord_shiftLeft, biiMk_evalWord_ofMap, O.preoperad.biiComp_biiMk,
      O.preoperad.biiComp_biiMk, O.braiding (evalWord p₀ v) (O.preoperad.id a)]
  · obtain ⟨a, q, p, v, _, rfl, rfl⟩ := wordSim3_iff.mp h3
    rw [biiMk_evalWord_shiftBoth, biiMk_evalWord_shiftBoth]; congr 2
    rw [biiMk_evalWord_comp, biiMk_evalWord_comp, biiMk_evalWord_ofMap, biiMk_evalWord_shiftLeft,
      biiMk_evalWord_shiftRight, biiMk_evalWord_ofMap, O.preoperad.biiComp_biiMk,
      O.preoperad.biiComp_biiMk, O.braiding (O.preoperad.id a) (evalWord p₀ v)]
  · obtain ⟨a, q, p, v, _, rfl, rfl⟩ := wordSim4_iff.mp h4
    rw [biiMk_evalWord_shiftBoth, biiMk_evalWord_shiftBoth]; congr 2
    rw [biiMk_evalWord_comp, biiMk_evalWord_comp, biiMk_evalWord_ofMap, biiMk_evalWord_tensorPow,
      biiMk_evalWord_ofMap, O.preoperad.biiComp_biiMk, O.preoperad.biiComp_biiMk,
      O.branching a (evalWord p₀ v)]

private lemma biiMk_evalWord_eq_of_approx {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {w w' : Word X} (h : WordApprox w w') :
    O.preoperad.biiMk (evalWord p₀ w) = O.preoperad.biiMk (evalWord p₀ w') := by
  induction h with
  | of_sim hs => exact biiMk_evalWord_eq_of_sim p₀ hs
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ huv hu'v' ihu ihv =>
    rw [biiMk_evalWord_comp p₀ _ _ huv, biiMk_evalWord_comp p₀ _ _ hu'v', ihu, ihv]

/-- Word congruence `w ≈ w'` implies heterogeneous equality of `evalWord p₀ w` and
`evalWord p₀ w'`. -/
theorem evalWord_heq_of_approx {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {w w' : Word X} (h : WordApprox w w') :
    HEq (evalWord p₀ w) (evalWord p₀ w') :=
  ((O.preoperad.biiMk_eq_iff).mp (biiMk_evalWord_eq_of_approx p₀ h)).2.2

/-- Typed invariance of `evalWord p₀` on `WordHom X m n` under `WordApprox`. -/
theorem evalWord_castHom_eq_of_approx {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {m n : ℕ} {u v : WordHom X m n}
    (h : WordApprox u.1 v.1) :
    O.preoperad.castHom u.2.1 u.2.2 (evalWord p₀ u.1) =
      O.preoperad.castHom v.2.1 v.2.2 (evalWord p₀ v.1) := by
  apply (O.preoperad.biiMk_inj).mp; rw [biiMk_castHom, biiMk_castHom]
  exact biiMk_evalWord_eq_of_approx p₀ h

/-- Induced Eggert-operad morphism `\chi : \mathrm{FREE}_0(X) → O` extending `p_0 : X → O`. -/
def liftFreeOperad {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) : EggertOperadHom (freeOperad X) O where
  toPreoperadHom :=
    { map := fun x ↦
        Quot.liftOn x (fun u ↦ O.preoperad.castHom u.2.1 u.2.2 (evalWord p₀ u.1))
          (by intro _ _ hab; exact evalWord_castHom_eq_of_approx p₀ hab)
      map_id := fun m ↦ by
        apply (O.preoperad.biiMk_inj).mp
        change O.preoperad.biiMk
            (O.preoperad.castHom (Word.src_id X m) (Word.tgt_id X m)
              (evalWord p₀ (Word.id X m))) = O.preoperad.biiMk (O.preoperad.id m)
        rw [biiMk_castHom, biiMk_evalWord_id]
      map_comp := fun x y ↦ by
        refine Quot.inductionOn x fun u ↦ Quot.inductionOn y fun v ↦ ?_
        apply (O.preoperad.biiMk_inj).mp
        change O.preoperad.biiMk (O.preoperad.castHom _ _ (evalWord p₀ (u.comp v).1)) =
          O.preoperad.biiMk (O.preoperad.comp
            (O.preoperad.castHom u.2.1 u.2.2 (evalWord p₀ u.1))
            (O.preoperad.castHom v.2.1 v.2.2 (evalWord p₀ v.1)))
        rw [biiMk_castHom, ← O.preoperad.biiComp_biiMk, biiMk_castHom, biiMk_castHom]
        exact biiMk_evalWord_comp p₀ u.1 v.1 (u.2.2.trans v.2.1.symm)
      map_boxtimes := fun x x' ↦ by
        refine Quot.inductionOn x fun u ↦ Quot.inductionOn x' fun u' ↦ ?_
        apply (O.preoperad.biiMk_inj).mp
        change O.preoperad.biiMk (O.preoperad.castHom _ _ (evalWord p₀ (u.boxtimes u').1)) =
          O.preoperad.biiMk (O.preoperad.boxtimes
            (O.preoperad.castHom u.2.1 u.2.2 (evalWord p₀ u.1))
            (O.preoperad.castHom u'.2.1 u'.2.2 (evalWord p₀ u'.1)))
        have hR : O.preoperad.biiMk (O.preoperad.boxtimes
              (O.preoperad.castHom u.2.1 u.2.2 (evalWord p₀ u.1))
              (O.preoperad.castHom u'.2.1 u'.2.2 (evalWord p₀ u'.1))) =
            O.preoperad.biiMk (O.preoperad.boxtimes (evalWord p₀ u.1) (evalWord p₀ u'.1)) := by
          rw [← O.preoperad.mul_biiMk, biiMk_castHom, biiMk_castHom, O.preoperad.mul_biiMk]
        rw [biiMk_castHom, hR, WordHom.boxtimes_coe, biiMk_evalWord_comp,
          biiMk_evalWord_shiftRight, biiMk_evalWord_shiftLeft,
          O.preoperad.biiComp_biiMk, O.preoperad.comp_boxtimes_id_id_boxtimes] }
  comp_structHom := by
    ext m n f
    apply (O.preoperad.biiMk_inj).mp
    change O.preoperad.biiMk (O.preoperad.castHom (Word.src_ofMap f) (Word.tgt_ofMap f)
        (evalWord p₀ (Word.ofMap f))) = O.preoperad.biiMk (O.structHom.map f)
    rw [biiMk_castHom, biiMk_evalWord_ofMap]

theorem liftFreeOperad_def {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) {m n : ℕ} (w : Word X)
    (hs : w.src = m) (ht : w.tgt = n) :
    (liftFreeOperad p₀).map (w.toFreePreAt hs ht) = O.preoperad.castHom hs ht (evalWord p₀ w) :=
  rfl
@[simp] theorem liftFreeOperad_map_toFreePre {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (w : Word X) :
    (liftFreeOperad p₀).map w.toFreePre = evalWord p₀ w := rfl
@[simp] theorem liftFreeOperad_map_freeGen {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) (x : X.Carrier) :
    (liftFreeOperad p₀).map (freeGen x) = extractHom p₀ x := by
  apply (O.preoperad.biiMk_inj).mp
  rw [freeGen_def, liftFreeOperad_def, biiMk_castHom, evalWord_ofGen]
  have h1 : O.preoperad.biiMk (O.preoperad.boxtimes
        (O.preoperad.boxtimes (O.preoperad.id 0) (extractHom p₀ x)) (O.preoperad.id 0)) =
      O.preoperad.biiMk (O.preoperad.id 0) * O.preoperad.biiMk (extractHom p₀ x) *
        O.preoperad.biiMk (O.preoperad.id 0) := rfl
  exact h1.trans (by rw [← O.preoperad.one_toBiindexedSet_eq, one_mul, mul_one])
@[simp] theorem liftFreeOperad_spec {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) :
    (freeIncl X).seq (liftFreeOperad p₀).toBiindexedHom = p₀ := by
  ext x
  change O.preoperad.biiMk ((liftFreeOperad p₀).map (freeGen x)) = p₀ x
  rw [liftFreeOperad_map_freeGen]
  exact biiMk_extractHom p₀ x
theorem liftFreeOperad_comp_structHom {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) :
    (freeStructHom X).seq (liftFreeOperad p₀).toPreoperadHom = O.structHom :=
  (liftFreeOperad p₀).comp_structHom

private lemma operadHom_map_toFreePreAt_eq_evalWord {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (φ : EggertOperadHom (freeOperad X) O) :
    ∀ {m n : ℕ} (w : Word X) (hs : w.src = m) (ht : w.tgt = n),
      φ.map (w.toFreePreAt hs ht) =
        O.preoperad.castHom hs ht (evalWord ((freeIncl X).seq φ.toBiindexedHom) w) := by
  suffices ∀ w : Word X,
      O.preoperad.biiMk (φ.map (w.toFreePreAt rfl rfl)) =
        O.preoperad.biiMk (evalWord ((freeIncl X).seq φ.toBiindexedHom) w) by
    intro m n w hs ht; subst hs ht; exact (O.preoperad.biiMk_inj).mp (this w)
  refine Word.gen_comp_induction (fun f ↦ ?_) (fun l x r ↦ ?_) (fun u v huv ihu ihv ↦ ?_)
  · have hEq : (freeOperad X).preoperad.biiMk ((Word.ofMap f : Word X).toFreePreAt rfl rfl) =
        (freeOperad X).preoperad.biiMk ((freeOperad X).structHom.map f) :=
      (freePreoperad X).biiMk_eq_iff.mpr
        ⟨Word.src_ofMap f, Word.tgt_ofMap f,
          Word.toFreePreAt_heq rfl rfl (Word.src_ofMap f) (Word.tgt_ofMap f) (WordApprox.refl _)⟩
    have hL : O.preoperad.biiMk (φ.map ((Word.ofMap f : Word X).toFreePreAt rfl rfl)) =
        φ.toPreoperadHom.toBiindexedHom
          ((freeOperad X).preoperad.biiMk ((Word.ofMap f : Word X).toFreePreAt rfl rfl)) := rfl
    rw [hL, hEq, biiMk_evalWord_ofMap]
    exact congrArg O.preoperad.biiMk (φ.map_structHom f)
  · have hgen : (Word.ofGen l x r).toFreePreAt rfl rfl =
        (freeOperad X).preoperad.boxtimes
          ((freeOperad X).preoperad.boxtimes ((freeOperad X).preoperad.id l) (freeGen x))
          ((freeOperad X).preoperad.id r) :=
      (freePreoperad_id_boxtimes_freeGen_boxtimes_id l x r).symm
    have hmap : φ.map ((Word.ofGen l x r).toFreePreAt rfl rfl) =
        O.preoperad.boxtimes
          (O.preoperad.boxtimes (O.preoperad.id l) (φ.map (freeGen x))) (O.preoperad.id r) := by
      rw [hgen]
      exact (φ.map_boxtimes _ _).trans
        (congrArg₂ O.preoperad.boxtimes
          ((φ.map_boxtimes _ _).trans (congrArg₂ O.preoperad.boxtimes (φ.map_id l) rfl))
          (φ.map_id r))
    have hx : φ.map (freeGen x) = extractHom ((freeIncl X).seq φ.toBiindexedHom) x := by
      apply (O.preoperad.biiMk_inj).mp
      exact (biiMk_extractHom ((freeIncl X).seq φ.toBiindexedHom) x).symm
    exact congrArg O.preoperad.biiMk
      (hmap.trans ((congrArg (fun g ↦ O.preoperad.boxtimes
        (O.preoperad.boxtimes (O.preoperad.id l) g) (O.preoperad.id r)) hx).trans
        (evalWord_ofGen ((freeIncl X).seq φ.toBiindexedHom) l x r).symm))
  · have hcomp : (freeOperad X).preoperad.biiMk ((u.comp v huv).toFreePreAt rfl rfl) =
        (freeOperad X).preoperad.biiComp
          ((freeOperad X).preoperad.biiMk (u.toFreePreAt rfl rfl))
          ((freeOperad X).preoperad.biiMk (v.toFreePreAt rfl rfl)) := by
      have hv_cast : (freePreoperad X).biiMk (v.toFreePreAt rfl rfl) =
          (freePreoperad X).biiMk (v.toFreePreAt huv.symm rfl) :=
        (freePreoperad X).biiMk_eq_iff.mpr
          ⟨huv.symm, rfl, Word.toFreePreAt_heq _ _ _ _ (WordApprox.refl _)⟩
      have hu_comp := freePreoperad_comp_toFreePreAt u v rfl rfl huv.symm rfl huv
      change (freePreoperad X).biiMk ((u.comp v huv).toFreePreAt rfl rfl) =
        (freePreoperad X).biiComp ((freePreoperad X).biiMk (u.toFreePreAt rfl rfl))
          ((freePreoperad X).biiMk (v.toFreePreAt rfl rfl))
      rw [hv_cast, (freePreoperad X).biiComp_biiMk, hu_comp]
      exact (freePreoperad X).biiMk_eq_iff.mpr
        ⟨Word.src_comp u v huv, Word.tgt_comp u v huv,
          Word.toFreePreAt_heq _ _ _ _ (WordApprox.refl _)⟩
    have hL : O.preoperad.biiMk (φ.map ((u.comp v huv).toFreePreAt rfl rfl)) =
        φ.toPreoperadHom.toBiindexedHom
          ((freeOperad X).preoperad.biiMk ((u.comp v huv).toFreePreAt rfl rfl)) := rfl
    have htgt : (freeOperad X).preoperad.toBiindexedSet.tgt
          ((freeOperad X).preoperad.biiMk (u.toFreePreAt rfl rfl)) =
        (freeOperad X).preoperad.toBiindexedSet.src
          ((freeOperad X).preoperad.biiMk (v.toFreePreAt rfl rfl)) := huv
    rw [hL, hcomp, toBiindexedHom_biiComp φ.toPreoperadHom _ _ htgt]
    change O.preoperad.biiComp (O.preoperad.biiMk (φ.map (u.toFreePreAt rfl rfl)))
        (O.preoperad.biiMk (φ.map (v.toFreePreAt rfl rfl))) = _
    rw [ihu, ihv, ← biiMk_evalWord_comp]

/-- Two Eggert-operad morphisms out of `freeOperad X` are equal if they agree on `freeGen x` for
every generator `x ∈ X`. -/
theorem freeOperad_hom_ext_of_gen {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    {φ₁ ψ₁ : EggertOperadHom (freeOperad X) O}
    (h : ∀ x : X.Carrier, φ₁.map (freeGen x) = ψ₁.map (freeGen x)) : φ₁ = ψ₁ := by
  have hIncl : (freeIncl X).seq φ₁.toBiindexedHom = (freeIncl X).seq ψ₁.toBiindexedHom := by
    ext x
    change O.preoperad.biiMk (φ₁.map (freeGen x)) = O.preoperad.biiMk (ψ₁.map (freeGen x))
    rw [h x]
  ext m n z
  refine Quot.inductionOn z fun ⟨w, hs, ht⟩ ↦ ?_
  change φ₁.map (w.toFreePreAt hs ht) = ψ₁.map (w.toFreePreAt hs ht)
  rw [operadHom_map_toFreePreAt_eq_evalWord φ₁ w hs ht,
    operadHom_map_toFreePreAt_eq_evalWord ψ₁ w hs ht, hIncl]

/-- Two Eggert-operad morphisms out of `freeOperad X` are equal if their restrictions along
`freeIncl X` agree. -/
theorem freeOperad_hom_ext {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    {φ₁ ψ₁ : EggertOperadHom (freeOperad X) O}
    (h : (freeIncl X).seq φ₁.toBiindexedHom = (freeIncl X).seq ψ₁.toBiindexedHom) : φ₁ = ψ₁ := by
  refine freeOperad_hom_ext_of_gen fun x ↦ ?_
  have hx : O.preoperad.biiMk (φ₁.map (freeGen x)) = O.preoperad.biiMk (ψ₁.map (freeGen x)) :=
    congrArg (fun p : BiindexedHom X O.toBiindexedSet ↦ p x) h
  exact (O.preoperad.biiMk_inj).mp hx

/-- Uniqueness of the operad morphism `\chi : \mathrm{FREE}_0(X) → O` extending `p_0 : X → O`. -/
theorem liftFreeOperad_unique {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    {p₀ : BiindexedHom X O.toBiindexedSet} {φ₀ : EggertOperadHom (freeOperad X) O}
    (hφ₀ : (freeIncl X).seq φ₀.toBiindexedHom = p₀) : φ₀ = liftFreeOperad p₀ :=
  freeOperad_hom_ext (hφ₀.trans (liftFreeOperad_spec p₀).symm)

/-- Universal property of `\mathrm{FREE}_0(X)`: for every Eggert-operad `O` and every morphism of
biindexed sets `p_0 : X → O`, there exists a unique morphism of Eggert-operads
`\chi : \mathrm{FREE}_0(X) → O` satisfying `\mathsf{fr}_{0, X} · \chi = p_0`. -/
theorem existsUnique_freeOperad_lift {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) :
    ∃! χ : EggertOperadHom (freeOperad X) O, (freeIncl X).seq χ.toBiindexedHom = p₀ :=
  ⟨liftFreeOperad p₀, liftFreeOperad_spec p₀, fun _ hχ ↦ liftFreeOperad_unique hχ⟩

/-- Canonical bijection between Eggert-operad morphisms `\mathrm{FREE}_0(X) → O` and morphisms of
biindexed sets `X → O`. -/
def freeOperadHomEquiv (X : BiindexedSet.{u}) (O : EggertOperad.{v}) :
    EggertOperadHom (freeOperad X) O ≃ BiindexedHom X O.toBiindexedSet where
  toFun χ := (freeIncl X).seq χ.toBiindexedHom
  invFun p₀ := liftFreeOperad p₀
  left_inv _ := (liftFreeOperad_unique rfl).symm
  right_inv p₀ := liftFreeOperad_spec p₀
@[simp] theorem freeOperadHomEquiv_apply {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (χ : EggertOperadHom (freeOperad X) O) :
    freeOperadHomEquiv X O χ = (freeIncl X).seq χ.toBiindexedHom := rfl
@[simp] theorem freeOperadHomEquiv_symm_apply {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet) :
    (freeOperadHomEquiv X O).symm p₀ = liftFreeOperad p₀ := rfl

/-- Fiberwise constructor for Eggert-operad morphisms `\mathrm{FREE}_0(X) → O` from a family of
typed target operations `g : ∀ x : X.Carrier, O(s_X(x), t_X(x))`. -/
def liftFreeOperadOfGen {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x)) :
    EggertOperadHom (freeOperad X) O :=
  liftFreeOperad (biindexedHomOfGen g)
theorem liftFreeOperadOfGen_def {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x)) :
    liftFreeOperadOfGen g = liftFreeOperad (biindexedHomOfGen g) := rfl
@[simp] theorem liftFreeOperadOfGen_map_freeGen {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x)) (x : X.Carrier) :
    (liftFreeOperadOfGen g).map (freeGen x) = g x :=
  liftFreeOperad_map_freeGen (biindexedHomOfGen g) x

/-- Fiberwise universal property of `\mathrm{FREE}_0(X)`. -/
theorem existsUnique_freeOperad_lift_of_gen {X : BiindexedSet.{u}} {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x)) :
    ∃! χ : EggertOperadHom (freeOperad X) O, ∀ x : X.Carrier, χ.map (freeGen x) = g x :=
  ⟨liftFreeOperadOfGen g, liftFreeOperadOfGen_map_freeGen g,
    fun _ hχ ↦ freeOperad_hom_ext_of_gen fun x ↦
      (hχ x).trans (liftFreeOperadOfGen_map_freeGen g x).symm⟩

/-! ### Presented Eggert-operads `\mathrm{op}\langle X \mid Y \rangle` -/

/-- The Eggert-operad `\mathrm{op}\langle X \mid Y \rangle := \mathrm{FREE}_0(X) / (≡_Y)`
generated by `X` subject to a relation subset `Y ⊆ \mathrm{FREE}_0(X) ⊠_bii \mathrm{FREE}_0(X)`. -/
abbrev presentedOperad (X : BiindexedSet.{u})
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) : EggertOperad.{u} :=
  factorOperadBy (freeOperad X) Y
theorem presentedOperad_def (X : BiindexedSet.{u})
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) :
    presentedOperad X Y = factorOperadBy (freeOperad X) Y := rfl

/-- Equality of generated multiplicative congruences on `freePreoperad X` yields literal equality
`\mathrm{op}\langle X \mid Y_1 \rangle = \mathrm{op}\langle X \mid Y_2 \rangle`. -/
theorem presentedOperad_congr {X : BiindexedSet.{u}}
    {Y₁ Y₂ : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier}
    (hEq : equivGenSet (freeOperad X).preoperad Y₁ = equivGenSet (freeOperad X).preoperad Y₂) :
    presentedOperad X Y₁ = presentedOperad X Y₂ := factorOperadBy_congr hEq

/-- Canonical quotient morphism `\mathrm{FREE}_0(X) → \mathrm{op}\langle X \mid Y \rangle`. -/
abbrev presentedOperadQuotHom (X : BiindexedSet.{u})
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) :
    EggertOperadHom (freeOperad X) (presentedOperad X Y) :=
  factorOperadByHom (freeOperad X) Y

/-- Canonical image of a generator `x ∈ X` inside `\mathrm{op}\langle X \mid Y \rangle`. -/
def presentedGen {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) (x : X.Carrier) :
    (presentedOperad X Y).preoperad.Hom (X.src x) (X.tgt x) :=
  (presentedOperadQuotHom X Y).map (freeGen x)
theorem presentedGen_def {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) (x : X.Carrier) :
    presentedGen Y x = (presentedOperadQuotHom X Y).map (freeGen x) := rfl

/-- Canonical inclusion of generators `X → \mathrm{op}\langle X \mid Y \rangle`. -/
def presentedIncl (X : BiindexedSet.{u})
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) :
    BiindexedHom X (presentedOperad X Y).toBiindexedSet :=
  (freeIncl X).seq (presentedOperadQuotHom X Y).toBiindexedHom
theorem presentedIncl_def (X : BiindexedSet.{u})
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) :
    presentedIncl X Y = (freeIncl X).seq (presentedOperadQuotHom X Y).toBiindexedHom := rfl
@[simp] theorem presentedIncl_apply (X : BiindexedSet.{u})
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) (x : X.Carrier) :
    presentedIncl X Y x = (presentedOperad X Y).preoperad.biiMk (presentedGen Y x) := rfl

/-- Two operad morphisms out of `\mathrm{op}\langle X \mid Y \rangle` agree if they agree on
every generator `presentedGen Y x`. -/
theorem presentedOperad_hom_ext_of_gen {X : BiindexedSet.{u}}
    {Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier} {O : EggertOperad.{v}}
    {ψ₁ ψ₂ : EggertOperadHom (presentedOperad X Y) O}
    (h : ∀ x : X.Carrier, ψ₁.map (presentedGen Y x) = ψ₂.map (presentedGen Y x)) : ψ₁ = ψ₂ :=
  factorOperadByHom_hom_ext (freeOperad_hom_ext_of_gen h)

/-- Two operad morphisms out of `\mathrm{op}\langle X \mid Y \rangle` agree if their restrictions
along `presentedIncl X Y` agree. -/
theorem presentedOperad_hom_ext {X : BiindexedSet.{u}}
    {Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier} {O : EggertOperad.{v}}
    {ψ₁ ψ₂ : EggertOperadHom (presentedOperad X Y) O}
    (h : (presentedIncl X Y).seq ψ₁.toBiindexedHom =
      (presentedIncl X Y).seq ψ₂.toBiindexedHom) : ψ₁ = ψ₂ := by
  refine factorOperadByHom_hom_ext (freeOperad_hom_ext ?_)
  simpa only [presentedIncl_def, BiindexedHom.seq_assoc, ← EggertOperadHom.seq_toBiindexedHom]
    using h

/-- Universal extension `\mathrm{op}\langle X \mid Y \rangle → O` from `p_0 : X → O` respecting
every relation in `Y`. -/
def liftPresentedOperad {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet)
    (hY : ∀ p ∈ Y, (liftFreeOperad p₀).toBiindexedHom p.1.1 =
      (liftFreeOperad p₀).toBiindexedHom p.1.2) : EggertOperadHom (presentedOperad X Y) O :=
  liftFactorOperadBy Y (liftFreeOperad p₀) hY
@[simp] theorem liftPresentedOperad_map_presentedGen {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet)
    (hY : ∀ p ∈ Y, (liftFreeOperad p₀).toBiindexedHom p.1.1 =
      (liftFreeOperad p₀).toBiindexedHom p.1.2) (x : X.Carrier) :
    (liftPresentedOperad Y p₀ hY).map (presentedGen Y x) = extractHom p₀ x :=
  liftFreeOperad_map_freeGen p₀ x
@[simp] theorem liftPresentedOperad_spec {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet)
    (hY : ∀ p ∈ Y, (liftFreeOperad p₀).toBiindexedHom p.1.1 =
      (liftFreeOperad p₀).toBiindexedHom p.1.2) :
    (presentedIncl X Y).seq (liftPresentedOperad Y p₀ hY).toBiindexedHom = p₀ := by
  rw [presentedIncl_def, BiindexedHom.seq_assoc, ← EggertOperadHom.seq_toBiindexedHom,
    liftPresentedOperad, liftFactorOperadBy_spec, liftFreeOperad_spec]

/-- Combined universal property of `\mathrm{op}\langle X \mid Y \rangle`. -/
theorem existsUnique_presentedOperad_lift {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (p₀ : BiindexedHom X O.toBiindexedSet)
    (hY : ∀ p ∈ Y, (liftFreeOperad p₀).toBiindexedHom p.1.1 =
      (liftFreeOperad p₀).toBiindexedHom p.1.2) :
    ∃! ψ : EggertOperadHom (presentedOperad X Y) O,
      (presentedIncl X Y).seq ψ.toBiindexedHom = p₀ :=
  ⟨liftPresentedOperad Y p₀ hY, liftPresentedOperad_spec Y p₀ hY,
    fun _ hψ ↦ presentedOperad_hom_ext (hψ.trans (liftPresentedOperad_spec Y p₀ hY).symm)⟩

/-- Fiberwise constructor for operad morphisms `\mathrm{op}\langle X \mid Y \rangle → O`. -/
def liftPresentedOperadOfGen {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x))
    (hY : ∀ {m n : ℕ} (a b : (freeOperad X).preoperad.Hom m n),
      (freeOperad X).preoperad.biiPair a b ∈ Y →
        (liftFreeOperadOfGen g).map a = (liftFreeOperadOfGen g).map b) :
    EggertOperadHom (presentedOperad X Y) O :=
  liftFactorOperadByOfMap Y (liftFreeOperadOfGen g) hY
@[simp] theorem liftPresentedOperadOfGen_map_presentedGen {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x))
    (hY : ∀ {m n : ℕ} (a b : (freeOperad X).preoperad.Hom m n),
      (freeOperad X).preoperad.biiPair a b ∈ Y →
        (liftFreeOperadOfGen g).map a = (liftFreeOperadOfGen g).map b) (x : X.Carrier) :
    (liftPresentedOperadOfGen Y g hY).map (presentedGen Y x) = g x :=
  liftFreeOperadOfGen_map_freeGen g x

/-- Fiberwise universal property of `\mathrm{op}\langle X \mid Y \rangle`. -/
theorem existsUnique_presentedOperad_lift_of_gen {X : BiindexedSet.{u}}
    (Y : Set (freeOperad X).preoperad.toBiindexedSet.btimesSq.Carrier) {O : EggertOperad.{v}}
    (g : ∀ x : X.Carrier, O.preoperad.Hom (X.src x) (X.tgt x))
    (hY : ∀ {m n : ℕ} (a b : (freeOperad X).preoperad.Hom m n),
      (freeOperad X).preoperad.biiPair a b ∈ Y →
        (liftFreeOperadOfGen g).map a = (liftFreeOperadOfGen g).map b) :
    ∃! ψ : EggertOperadHom (presentedOperad X Y) O,
      ∀ x : X.Carrier, ψ.map (presentedGen Y x) = g x :=
  ⟨liftPresentedOperadOfGen Y g hY, liftPresentedOperadOfGen_map_presentedGen Y g hY,
    fun _ hψ ↦ presentedOperad_hom_ext_of_gen fun x ↦
      (hψ x).trans (liftPresentedOperadOfGen_map_presentedGen Y g hY x).symm⟩

end Papers.arxiv_2305_01854
