module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emzar Khmaladze, Manuel Ladra, "$q$-crossed
   modules and $q$-capability of Lie algebras", arXiv:2306.01380v2,
   https://arxiv.org/abs/2306.01380v2, DOI: https://doi.org/10.1142/s0219498825501233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01380.QCrossedModule
public import Mathlib.Algebra.Lie.Solvable

import Mathlib.Algebra.Lie.IdealOperations

/-!
# Non-Abelian $q$-Tensor and $q$-Exterior Products of Lie Algebras

Formalizes Section 2 of Emzar Khmaladze and Manuel Ladra, *$q$-crossed modules and
$q$-capability of Lie algebras*, `arXiv:2306.01380` (`main.tex`,
lines 260–359), over a commutative ring `R` and `q : ℕ`:
1. `QTensor`, `tm`, `qBrace`, `(t1)`–`(t10)`, `QTensor.hom_ext`, `qTensorLift`, `qTensorLiftZero`.
2. `QExterior`, `qExteriorMk`, `wedge`, `qBraceExt`, `(11)`, `QExterior.hom_ext`, `qExteriorLift`.
3. `mapQTensor`, `mapQExterior`, `congrQTensor`, `congrQExterior`, surjectivity.
4. `qHash`, `xiTensor`, `xiExterior`, `qBrace_xiTensor`, `qBrace_xiExterior` (Lemma 2.4).
5. `qTensorAct`, `qExteriorAct`, `qTensorCrossedModule`, `qExteriorCrossedModule` (Prop. 2.6).
6. `IsQPerfect`, `qTensorEquivQExteriorOfIsQPerfect`, universal `q`-central extension (Remark).

Source correspondence: `\label{t1}`–`\label{t11}` (ll. 266–297), `\ref{lemma xi}` (ll. 303–332),
`\ref{Prop 2.6}` (ll. 334–349), $H \#_q L$ & Remark (ll. 351–358). Errata: none in scope
(line 338 prints $h \otimes [g', g]$ in the exterior formula where $h \wedge [g', g]$ is meant).
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

universe uR uL uL' uL'' uM uE

private lemma coe_nsmul_ideal {R : Type uR} [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (n : ℕ) (h : H) :
    ((n • h : H) : L) = n • (h : L) := by
  rw [← Nat.cast_smul_eq_nsmul R, SetLike.val_smul, Nat.cast_smul_eq_nsmul]

private lemma coe_bracket_ideal {R : Type uR} [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (h₁ h₂ : H) :
    ((⁅h₁, h₂⁆ : H) : L) = ⁅(h₁ : L), (h₂ : L)⁆ := by
  rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket]

private lemma q_cases (q : ℕ) {P : Prop} (h0 : q = 0 → P) (hp : 0 < q → P) : P :=
  if hq : 0 < q then hp hq else h0 (Nat.eq_zero_of_not_pos hq)

/-! ### 1. Generators, relations, and universal property of the non-abelian $q$-tensor product -/

/-- Generators of the non-abelian `q`-tensor product `H ⊗^q L`: tensor symbols `tm h g` for all
`q : ℕ`, together with brace symbols `brace hq h` when `0 < q`. -/
inductive QTensorGen (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : Type uL where
  | tm (h : H) (g : L) : QTensorGen R q L H
  | brace (hq : 0 < q) (h : H) : QTensorGen R q L H

private noncomputable abbrev flOf {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (g : QTensorGen R q L H) :
    FreeLieAlgebra R (QTensorGen R q L H) := FreeLieAlgebra.of R g

private inductive QTensorRel (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    FreeLieAlgebra R (QTensorGen R q L H) → Prop where
  | smul_left (r : R) (h : H) (g : L) :
      QTensorRel R q L H (r • flOf (.tm h g) - flOf (.tm (r • h) g))
  | smul_right (r : R) (h : H) (g : L) :
      QTensorRel R q L H (r • flOf (.tm h g) - flOf (.tm h (r • g)))
  | add_left (h h' : H) (g : L) :
      QTensorRel R q L H (flOf (.tm (h + h') g) - (flOf (.tm h g) + flOf (.tm h' g)))
  | add_right (h : H) (g g' : L) :
      QTensorRel R q L H (flOf (.tm h (g + g')) - (flOf (.tm h g) + flOf (.tm h g')))
  | lie_left (h h' : H) (g : L) :
      QTensorRel R q L H
        (flOf (.tm ⁅h, h'⁆ g) - (flOf (.tm h ⁅(h' : L), g⁆) - flOf (.tm h' ⁅(h : L), g⁆)))
  | lie_right (h : H) (g g' : L) :
      QTensorRel R q L H (flOf (.tm h ⁅g, g'⁆) -
        (flOf (.tm ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g) -
          flOf (.tm ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g')))
  | bracket_tm (h h' : H) (g g' : L) :
      QTensorRel R q L H (⁅flOf (.tm (q := q) h g), flOf (.tm (q := q) h' g')⁆ -
        flOf (.tm ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆))
  | bracket_brace_tm (hq : 0 < q) (h' h : H) (g : L) :
      QTensorRel R q L H (⁅flOf (.brace (q := q) hq h'), flOf (.tm (q := q) h g)⁆ -
        (flOf (.tm ⁅q • h', h⁆ g) + flOf (.tm h ⁅q • (h' : L), g⁆)))
  | brace_linear (hq : 0 < q) (r r' : R) (h h' : H) :
      QTensorRel R q L H
        (flOf (.brace hq (r • h + r' • h')) - (r • flOf (.brace hq h) + r' • flOf (.brace hq h')))
  | bracket_brace (hq : 0 < q) (h h' : H) :
      QTensorRel R q L H
        (⁅flOf (.brace (q := q) hq h), flOf (.brace (q := q) hq h')⁆ -
          flOf (.tm (q • h) (q • (h' : L))))
  | brace_lie (hq : 0 < q) (h : H) (g : L) :
      QTensorRel R q L H
        (flOf (.brace hq ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩) - q • flOf (.tm h g))

/-- Defining Lie ideal of relations for `QTensor R q L H` inside `FreeLieAlgebra R (QTensorGen)`.
At `q = 0`, only relations `(t1)`–`(t6)` are present; for `0 < q`, `(t1)`–`(t10)` are present. -/
noncomputable def qTensorRelIdeal (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    LieIdeal R (FreeLieAlgebra R (QTensorGen R q L H)) :=
  LieSubmodule.lieSpan R _ {x | QTensorRel R q L H x}

/-- The non-abelian `q`-tensor product `H ⊗^q L` of a Lie ideal `H` and its ambient Lie algebra
`L` over `R`. -/
abbrev QTensor (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : Type (max uR uL) :=
  FreeLieAlgebra R (QTensorGen R q L H) ⧸ qTensorRelIdeal R q L H

/-- Elementary tensor generator `h ⊗ g` in `QTensor R q L H`. -/
noncomputable def tm {R : Type uR} [CommRing R] (q : ℕ) {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (h : H) (g : L) : QTensor R q L H :=
  (qTensorRelIdeal R q L H).mkQ (FreeLieAlgebra.of R (QTensorGen.tm h g))

/-- Brace generator `{h}` in `QTensor R q L H`, equal to `0` when `q = 0`. -/
noncomputable def qBrace {R : Type uR} [CommRing R] (q : ℕ) {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (h : H) : QTensor R q L H :=
  if hq : 0 < q then
    (qTensorRelIdeal R q L H).mkQ (FreeLieAlgebra.of R (QTensorGen.brace hq h))
  else 0

private lemma mkQ_sub_zero {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L}
    {x y : FreeLieAlgebra R (QTensorGen R q L H)} (h : QTensorRel R q L H (x - y)) :
    (qTensorRelIdeal R q L H).mkQ x = (qTensorRelIdeal R q L H).mkQ y :=
  sub_eq_zero.mp <| by
    simpa [map_sub] using (LieIdeal.mkQ_eq_zero (I := qTensorRelIdeal R q L H)).mpr
      (LieSubmodule.subset_lieSpan h)

section QTensorAPI

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]
  {H : LieIdeal R L}

@[simp, grind =] theorem qBrace_zero_param (h : H) : qBrace 0 h = 0 := by simp [qBrace]

private lemma qBrace_of_pos (hq : 0 < q) (h : H) :
    qBrace q h = (qTensorRelIdeal R q L H).mkQ (FreeLieAlgebra.of R (QTensorGen.brace hq h)) := by
  simp [qBrace, hq]

/-- Relation `(1a)`: `r • (h ⊗ g) = (r • h) ⊗ g`. -/
theorem t1a (r : R) (h : H) (g : L) : r • tm q h g = tm q (r • h) g := by
  simpa [tm] using mkQ_sub_zero (QTensorRel.smul_left (q := q) r h g)
/-- Relation `(1b)`: `r • (h ⊗ g) = h ⊗ (r • g)`. -/
theorem t1b (r : R) (h : H) (g : L) : r • tm q h g = tm q h (r • g) := by
  simpa [tm] using mkQ_sub_zero (QTensorRel.smul_right (q := q) r h g)
/-- Combined relation `(1)`: `(r • h) ⊗ g = h ⊗ (r • g)`. -/
theorem t1 (r : R) (h : H) (g : L) : tm q (r • h) g = tm q h (r • g) :=
  (t1a r h g).symm.trans (t1b r h g)
/-- Relation `(2)`: `(h + h') ⊗ g = h ⊗ g + h' ⊗ g`. -/
theorem t2 (h h' : H) (g : L) : tm q (h + h') g = tm q h g + tm q h' g := by
  simpa [tm] using mkQ_sub_zero (QTensorRel.add_left (q := q) h h' g)
/-- Relation `(3)`: `h ⊗ (g + g') = h ⊗ g + h ⊗ g'`. -/
theorem t3 (h : H) (g g' : L) : tm q h (g + g') = tm q h g + tm q h g' := by
  simpa [tm] using mkQ_sub_zero (QTensorRel.add_right (q := q) h g g')
/-- Relation `(4)`: `[h, h'] ⊗ g = h ⊗ [h', g] - h' ⊗ [h, g]`. -/
theorem t4 (h h' : H) (g : L) :
    tm q ⁅h, h'⁆ g = tm q h ⁅(h' : L), g⁆ - tm q h' ⁅(h : L), g⁆ := by
  simpa [tm] using mkQ_sub_zero (QTensorRel.lie_left (q := q) h h' g)
/-- Relation `(5)`: `h ⊗ [g, g'] = [g', h] ⊗ g - [g, h] ⊗ g'`. -/
theorem t5 (h : H) (g g' : L) :
    tm q h ⁅g, g'⁆ =
      tm q ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g - tm q ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g' := by
  simpa [tm] using mkQ_sub_zero (QTensorRel.lie_right (q := q) h g g')
/-- Relation `(6)`: `[h ⊗ g, h' ⊗ g'] = [h, g] ⊗ [h', g']`. -/
theorem t6 (h h' : H) (g g' : L) :
    ⁅tm q h g, tm q h' g'⁆ =
      tm q ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆ := by
  simpa [tm, LieHom.map_lie] using mkQ_sub_zero (QTensorRel.bracket_tm (q := q) h h' g g')

@[simp, grind =] theorem tm_zero_left (g : L) : tm (R := R) q (0 : H) g = 0 := by
  simpa using (t1a (q := q) (0 : R) (0 : H) g).symm
@[simp, grind =] theorem tm_zero_right (h : H) : tm (R := R) q h (0 : L) = 0 := by
  simpa using (t1b (q := q) (0 : R) h (0 : L)).symm
theorem tm_neg_left (h : H) (g : L) : tm q (-h) g = -tm q h g := by
  rw [← neg_one_smul R h, ← t1a, neg_one_smul]
theorem tm_neg_right (h : H) (g : L) : tm q h (-g) = -tm q h g := by
  rw [← neg_one_smul R g, ← t1b, neg_one_smul]
theorem tm_sub_left (h h' : H) (g : L) : tm q (h - h') g = tm q h g - tm q h' g := by
  rw [sub_eq_add_neg, t2, tm_neg_left, sub_eq_add_neg]
theorem tm_sub_right (h : H) (g g' : L) : tm q h (g - g') = tm q h g - tm q h g' := by
  rw [sub_eq_add_neg, t3, tm_neg_right, sub_eq_add_neg]
theorem tm_nsmul_left (n : ℕ) (h : H) (g : L) : tm q (n • h) g = n • tm q h g := by
  rw [← Nat.cast_smul_eq_nsmul R, ← t1a, Nat.cast_smul_eq_nsmul]
theorem tm_nsmul_right (n : ℕ) (h : H) (g : L) : tm q h (n • g) = n • tm q h g := by
  rw [← Nat.cast_smul_eq_nsmul R, ← t1b, Nat.cast_smul_eq_nsmul]

/-- Relation `(7)`: `[{h'}, h ⊗ g] = [q • h', h] ⊗ g + h ⊗ [q • h', g]` for all `q : ℕ`. -/
theorem t7 (h' h : H) (g : L) :
    ⁅qBrace q h', tm q h g⁆ = tm q ⁅q • h', h⁆ g + tm q h ⁅q • (h' : L), g⁆ :=
  q_cases q (by rintro rfl; simp) fun hq ↦ by
    simpa [tm, qBrace_of_pos hq, LieHom.map_lie] using
      mkQ_sub_zero (QTensorRel.bracket_brace_tm (q := q) hq h' h g)
/-- Relation `(8)`: `{r • h + r' • h'} = r • {h} + r' • {h'}` for all `q : ℕ`. -/
theorem t8 (r r' : R) (h h' : H) :
    qBrace q (r • h + r' • h') = r • qBrace q h + r' • qBrace q h' :=
  q_cases q (by rintro rfl; simp) fun hq ↦ by
    simpa [qBrace_of_pos hq] using mkQ_sub_zero (QTensorRel.brace_linear (q := q) hq r r' h h')

@[simp, grind =] theorem qBrace_zero : qBrace (R := R) q (0 : H) = 0 := by
  simpa using t8 (q := q) (0 : R) (0 : R) (0 : H) (0 : H)
theorem qBrace_add (h h' : H) : qBrace q (h + h') = qBrace q h + qBrace q h' := by
  simpa using t8 (q := q) (1 : R) (1 : R) h h'
theorem qBrace_smul (r : R) (h : H) : qBrace q (r • h) = r • qBrace q h := by
  simpa using t8 (q := q) r (0 : R) h (0 : H)
theorem qBrace_neg (h : H) : qBrace q (-h) = -qBrace q h := by
  rw [← neg_one_smul R h, qBrace_smul, neg_one_smul]
theorem qBrace_sub (h h' : H) : qBrace q (h - h') = qBrace q h - qBrace q h' := by
  rw [sub_eq_add_neg, qBrace_add, qBrace_neg, sub_eq_add_neg]
theorem qBrace_nsmul (n : ℕ) (h : H) : qBrace q (n • h) = n • qBrace q h := by
  rw [← Nat.cast_smul_eq_nsmul R, qBrace_smul, Nat.cast_smul_eq_nsmul]

/-- Relation `(9)`: `[{h}, {h'}] = (q • h) ⊗ (q • h')` for all `q : ℕ`. -/
theorem t9 (h h' : H) : ⁅qBrace q h, qBrace q h'⁆ = tm q (q • h) (q • (h' : L)) :=
  q_cases q (by rintro rfl; simp) fun hq ↦ by
    simpa [tm, qBrace_of_pos hq, LieHom.map_lie] using
      mkQ_sub_zero (QTensorRel.bracket_brace (q := q) hq h h')
/-- Relation `(10)`: `{[h, g]} = q • (h ⊗ g)` for all `q : ℕ`. -/
theorem t10 (h : H) (g : L) :
    qBrace q ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ = q • tm q h g :=
  q_cases q (by rintro rfl; simp) fun hq ↦ by
    simpa [tm, qBrace_of_pos hq] using mkQ_sub_zero (QTensorRel.brace_lie (q := q) hq h g)

/-- The elementary tensors and brace elements span `QTensor R q L H` as a Lie subalgebra. -/
theorem QTensor.lieSpan_eq_top :
    LieSubalgebra.lieSpan R (QTensor R q L H)
      ({x : QTensor R q L H | ∃ (h : H) (g : L), tm q h g = x} ∪
        {x : QTensor R q L H | ∃ h : H, qBrace q h = x}) = ⊤ := by
  let S := LieSubalgebra.lieSpan R (QTensor R q L H)
    ({x | ∃ (h : H) (g : L), tm q h g = x} ∪ {x | ∃ h : H, qBrace q h = x})
  let φ : FreeLieAlgebra R (QTensorGen R q L H) →ₗ⁅R⁆ S := FreeLieAlgebra.lift R fun
    | .tm h g => ⟨tm q h g, LieSubalgebra.subset_lieSpan (Or.inl ⟨h, g, rfl⟩)⟩
    | .brace _ h => ⟨qBrace q h, LieSubalgebra.subset_lieSpan (Or.inr ⟨h, rfl⟩)⟩
  have hcomp : S.incl.comp φ = (qTensorRelIdeal R q L H).mkQ := FreeLieAlgebra.hom_ext
    (fun | .tm h g => by simp [φ, tm] | .brace hq h => by simp [φ, qBrace_of_pos hq])
  rw [eq_top_iff]; rintro y -; obtain ⟨z, rfl⟩ := (qTensorRelIdeal R q L H).surjective_mkQ y
  rw [← DFunLike.congr_fun hcomp z]; exact (φ z).2

/-- The elementary tensors and brace elements span `QTensor R q L H` linearly over `R`. -/
theorem QTensor.submodule_span_eq_top :
    Submodule.span R
      ({x : QTensor R q L H | ∃ (h : H) (g : L), tm q h g = x} ∪
        {x : QTensor R q L H | ∃ h : H, qBrace q h = x}) = ⊤ := by
  let G : Set (QTensor R q L H) :=
    {x | ∃ (h : H) (g : L), tm q h g = x} ∪ {x | ∃ h, qBrace q h = x}
  let M₀ := Submodule.span R G
  have hm {h : H} {g : L} : tm q h g ∈ M₀ := Submodule.subset_span (Or.inl ⟨h, g, rfl⟩)
  let S : LieSubalgebra R (QTensor R q L H) :=
    { M₀ with
      lie_mem' := fun {x y} hx hy ↦ by
        induction hx using Submodule.span_induction with
        | mem _ hu =>
          induction hy using Submodule.span_induction with
          | mem _ hv =>
            rcases hu with ⟨h₁, g₁, rfl⟩ | ⟨h₁, rfl⟩ <;>
              rcases hv with ⟨h₂, g₂, rfl⟩ | ⟨h₂, rfl⟩
            · rw [t6]; exact hm
            · rw [← lie_skew, t7]; exact M₀.neg_mem (M₀.add_mem hm hm)
            · rw [t7]; exact M₀.add_mem hm hm
            · rw [t9]; exact hm
          | zero => simp | add _ _ _ _ a b => rw [lie_add]; exact M₀.add_mem a b
          | smul _ _ _ a => rw [lie_smul]; exact M₀.smul_mem _ a
        | zero => simp | add _ _ _ _ a b => rw [add_lie]; exact M₀.add_mem a b
        | smul _ _ _ a => rw [smul_lie]; exact M₀.smul_mem _ a }
  have htop : LieSubalgebra.lieSpan R (QTensor R q L H) G ≤ S :=
    LieSubalgebra.lieSpan_le.mpr fun _ hx ↦ Submodule.subset_span hx
  rw [QTensor.lieSpan_eq_top] at htop
  exact eq_top_iff.mpr fun x _ ↦ htop (LieSubalgebra.mem_top x)

/-- Linear induction principle on `QTensor R q L H`. -/
@[elab_as_elim]
theorem QTensor.induction_on {p : QTensor R q L H → Prop}
    (tm_mem : ∀ (h : H) (g : L), p (tm q h g)) (qBrace_mem : ∀ (h : H), p (qBrace q h))
    (zero_mem : p 0) (add_mem : ∀ x y, p x → p y → p (x + y))
    (smul_mem : ∀ (r : R) x, p x → p (r • x)) (x : QTensor R q L H) : p x := by
  have hx : x ∈ (⊤ : Submodule R (QTensor R q L H)) := Submodule.mem_top
  rw [← QTensor.submodule_span_eq_top] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨h, g, rfl⟩ | ⟨h, rfl⟩ <;> [exact tm_mem h g; exact qBrace_mem h]
  | zero => exact zero_mem | add _ _ _ _ a b => exact add_mem _ _ a b
  | smul r _ _ a => exact smul_mem r _ a

/-- Two `R`-linear maps out of `QTensor R q L H` agreeing on all `tm q h g` and (when `0 < q`)
all `qBrace q h` are equal. -/
theorem QTensor.linearMap_ext {M : Type uM} [AddCommGroup M] [Module R M]
    {f₁ f₂ : QTensor R q L H →ₗ[R] M}
    (htm : ∀ (h : H) (g : L), f₁ (tm q h g) = f₂ (tm q h g))
    (hbrace : 0 < q → ∀ h : H, f₁ (qBrace q h) = f₂ (qBrace q h)) : f₁ = f₂ := by
  ext x; refine QTensor.induction_on htm (fun h ↦ q_cases q (by rintro rfl; simp) (hbrace · h))
    (by simp) (fun _ _ a b ↦ by simp [a, b]) (fun _ _ a ↦ by simp [a]) x

/-- Two Lie algebra homomorphisms out of `QTensor R q L H` agreeing on all `tm q h g` and (when
`0 < q`) all `qBrace q h` are equal. -/
theorem QTensor.hom_ext {M : Type uM} [LieRing M] [LieAlgebra R M]
    {f₁ f₂ : QTensor R q L H →ₗ⁅R⁆ M}
    (htm : ∀ (h : H) (g : L), f₁ (tm q h g) = f₂ (tm q h g))
    (hbrace : 0 < q → ∀ h : H, f₁ (qBrace q h) = f₂ (qBrace q h)) : f₁ = f₂ :=
  LieHom.ext fun x ↦ LinearMap.congr_fun (QTensor.linearMap_ext htm hbrace) x

/-- Universal property of `QTensor R q L H`: any assignment on `tm` and `qBrace` respecting
relations `(1)`–`(10)` (with `(7)`–`(10)` only needed when `0 < q`) lifts to `QTensor →ₗ⁅R⁆ M`. -/
noncomputable def qTensorLift {M : Type uM} [LieRing M] [LieAlgebra R M]
    (ftm : H → L → M) (fbrace : H → M)
    (ht1a : ∀ (r : R) (h : H) (g : L), r • ftm h g = ftm (r • h) g)
    (ht1b : ∀ (r : R) (h : H) (g : L), r • ftm h g = ftm h (r • g))
    (ht2 : ∀ (h h' : H) (g : L), ftm (h + h') g = ftm h g + ftm h' g)
    (ht3 : ∀ (h : H) (g g' : L), ftm h (g + g') = ftm h g + ftm h g')
    (ht4 : ∀ (h h' : H) (g : L), ftm ⁅h, h'⁆ g = ftm h ⁅(h' : L), g⁆ - ftm h' ⁅(h : L), g⁆)
    (ht5 : ∀ (h : H) (g g' : L), ftm h ⁅g, g'⁆ =
      ftm ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g - ftm ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g')
    (ht6 : ∀ (h h' : H) (g g' : L),
      ⁅ftm h g, ftm h' g'⁆ = ftm ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆)
    (ht7 : 0 < q → ∀ (h' h : H) (g : L),
      ⁅fbrace h', ftm h g⁆ = ftm ⁅q • h', h⁆ g + ftm h ⁅q • (h' : L), g⁆)
    (ht8 : 0 < q → ∀ (r r' : R) (h h' : H),
      fbrace (r • h + r' • h') = r • fbrace h + r' • fbrace h')
    (ht9 : 0 < q → ∀ (h h' : H), ⁅fbrace h, fbrace h'⁆ = ftm (q • h) (q • (h' : L)))
    (ht10 : 0 < q → ∀ (h : H) (g : L),
      fbrace ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ = q • ftm h g) :
    QTensor R q L H →ₗ⁅R⁆ M :=
  let φ : FreeLieAlgebra R (QTensorGen R q L H) →ₗ⁅R⁆ M :=
    FreeLieAlgebra.lift R fun | .tm h g => ftm h g | .brace _ h => fbrace h
  (qTensorRelIdeal R q L H).liftQ φ <| by
    rw [qTensorRelIdeal, LieSubmodule.lieSpan_le]
    rintro _ hx; rw [SetLike.mem_coe, LieHom.mem_ker]
    cases hx with
    | smul_left r h g => simp [φ, ht1a r h g]
    | smul_right r h g => simp [φ, ht1b r h g]
    | add_left h h' g => simp [φ, ht2 h h' g]
    | add_right h g g' => simp [φ, ht3 h g g']
    | lie_left h h' g => simp only [φ, map_sub, FreeLieAlgebra.lift_of_apply]; rw [ht4, sub_self]
    | lie_right h g g' => simp [φ, ht5 h g g']
    | bracket_tm h h' g g' => simp [φ, ht6 h h' g g']
    | bracket_brace_tm hq h' h g => simp [φ, ht7 hq h' h g]
    | brace_linear hq r r' h h' => simp [φ, ht8 hq r r' h h']
    | bracket_brace hq h h' => simp [φ, ht9 hq h h']
    | brace_lie hq h g => simp [φ, ht10 hq h g]

@[simp, grind =] theorem qTensorLift_tm {M : Type uM} [LieRing M] [LieAlgebra R M]
    (ftm : H → L → M) (fbrace : H → M)
    (ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10) (h : H) (g : L) :
    qTensorLift ftm fbrace ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 (tm q h g) =
      ftm h g := by
  change (qTensorRelIdeal R q L H).liftQ _ _ (LieSubmodule.Quotient.mk _) = _
  rw [LieIdeal.liftQ_apply, FreeLieAlgebra.lift_of_apply]
@[simp, grind =] theorem qTensorLift_qBrace_of_pos {M : Type uM} [LieRing M] [LieAlgebra R M]
    (ftm : H → L → M) (fbrace : H → M)
    (ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10) (hq : 0 < q) (h : H) :
    qTensorLift ftm fbrace ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 (qBrace q h) =
      fbrace h := by
  rw [qBrace_of_pos hq]
  change (qTensorRelIdeal R q L H).liftQ _ _ (LieSubmodule.Quotient.mk _) = _
  rw [LieIdeal.liftQ_apply, FreeLieAlgebra.lift_of_apply]

/-- Universal property of `QTensor R 0 L H` (ordinary non-abelian tensor product). -/
noncomputable def qTensorLiftZero {M : Type uM} [LieRing M] [LieAlgebra R M] (ftm : H → L → M)
    (ht1a : ∀ (r : R) (h : H) (g : L), r • ftm h g = ftm (r • h) g)
    (ht1b : ∀ (r : R) (h : H) (g : L), r • ftm h g = ftm h (r • g))
    (ht2 : ∀ (h h' : H) (g : L), ftm (h + h') g = ftm h g + ftm h' g)
    (ht3 : ∀ (h : H) (g g' : L), ftm h (g + g') = ftm h g + ftm h g')
    (ht4 : ∀ (h h' : H) (g : L), ftm ⁅h, h'⁆ g = ftm h ⁅(h' : L), g⁆ - ftm h' ⁅(h : L), g⁆)
    (ht5 : ∀ (h : H) (g g' : L), ftm h ⁅g, g'⁆ =
      ftm ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g - ftm ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g')
    (ht6 : ∀ (h h' : H) (g g' : L),
      ⁅ftm h g, ftm h' g'⁆ = ftm ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆) :
    QTensor R 0 L H →ₗ⁅R⁆ M :=
  qTensorLift (q := 0) ftm (fun _ ↦ 0) ht1a ht1b ht2 ht3 ht4 ht5 ht6
    (by simp) (by simp) (by simp) (by simp)
@[simp, grind =] theorem qTensorLiftZero_tm {M : Type uM} [LieRing M] [LieAlgebra R M]
    (ftm : H → L → M) (ht1a ht1b ht2 ht3 ht4 ht5 ht6) (h : H) (g : L) :
    qTensorLiftZero ftm ht1a ht1b ht2 ht3 ht4 ht5 ht6 (tm 0 h g) = ftm h g :=
  qTensorLift_tm ftm (fun _ ↦ 0) ht1a ht1b ht2 ht3 ht4 ht5 ht6 _ _ _ _ h g

end QTensorAPI

/-! ### 2. Non-abelian $q$-exterior product -/

/-- Lie ideal of `QTensor R q L H` generated by the diagonal tensors `tm q h (h : L)`. -/
noncomputable def qExteriorRelIdeal (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : LieIdeal R (QTensor R q L H) :=
  LieSubmodule.lieSpan R (QTensor R q L H) {x | ∃ h : H, tm q h (h : L) = x}

/-- The non-abelian `q`-exterior product `H ∧^q L` as the quotient of `QTensor R q L H` by the
diagonal relation `h ⊗ h = 0`. -/
abbrev QExterior (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : Type (max uR uL) :=
  QTensor R q L H ⧸ qExteriorRelIdeal R q L H

/-- Canonical quotient homomorphism `QTensor R q L H →ₗ⁅R⁆ QExterior R q L H`. -/
noncomputable def qExteriorMk (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    QTensor R q L H →ₗ⁅R⁆ QExterior R q L H :=
  (qExteriorRelIdeal R q L H).mkQ

theorem qExteriorMk_def (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L]
    [LieAlgebra R L] (H : LieIdeal R L) : qExteriorMk R q L H = (qExteriorRelIdeal R q L H).mkQ :=
  by rfl
theorem qExteriorMk_surjective (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L]
    [LieAlgebra R L] (H : LieIdeal R L) : Function.Surjective (qExteriorMk R q L H) :=
  (qExteriorRelIdeal R q L H).surjective_mkQ
theorem qExteriorMk_ker (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL) [LieRing L]
    [LieAlgebra R L] (H : LieIdeal R L) : (qExteriorMk R q L H).ker = qExteriorRelIdeal R q L H :=
  (qExteriorRelIdeal R q L H).mkQ_ker

/-- Elementary wedge generator `h ∧ g` in `QExterior R q L H`. -/
noncomputable def wedge {R : Type uR} [CommRing R] (q : ℕ) {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (h : H) (g : L) : QExterior R q L H :=
  qExteriorMk R q L H (tm q h g)
/-- Brace generator `{h}` in `QExterior R q L H`, equal to `0` when `q = 0`. -/
noncomputable def qBraceExt {R : Type uR} [CommRing R] (q : ℕ) {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (h : H) : QExterior R q L H :=
  qExteriorMk R q L H (qBrace q h)

section QExteriorAPI

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]
  {H : LieIdeal R L}

@[simp, grind =] theorem qExteriorMk_tm (h : H) (g : L) :
    qExteriorMk R q L H (tm q h g) = wedge q h g := by rfl
@[simp, grind =] theorem qExteriorMk_qBrace (h : H) :
    qExteriorMk R q L H (qBrace q h) = qBraceExt q h := by rfl
@[simp, grind =] theorem qBraceExt_zero_param (h : H) : qBraceExt 0 h = 0 := by simp [qBraceExt]
@[simp, grind =] theorem qBraceExt_zero : qBraceExt (R := R) q (0 : H) = 0 := by simp [qBraceExt]

/-- Relation `(11)`: `h ∧ h = 0`. -/
@[simp, grind =] theorem wedge_self_eq_zero (h : H) : wedge (R := R) q h (h : L) = 0 :=
  (LieIdeal.mkQ_eq_zero (I := qExteriorRelIdeal R q L H)).mpr
    (LieSubmodule.subset_lieSpan ⟨h, rfl⟩)
@[simp, grind =] theorem wedge_zero_left (g : L) : wedge (R := R) q (0 : H) g = 0 := by
  rw [wedge, tm_zero_left, map_zero]
@[simp, grind =] theorem wedge_zero_right (h : H) : wedge (R := R) q h (0 : L) = 0 := by
  rw [wedge, tm_zero_right, map_zero]
theorem wedge_smul_left (r : R) (h : H) (g : L) : wedge q (r • h) g = r • wedge q h g := by
  rw [wedge, ← t1a, map_smul, wedge]
theorem wedge_smul_right (r : R) (h : H) (g : L) : wedge q h (r • g) = r • wedge q h g := by
  rw [wedge, ← t1b, map_smul, wedge]
theorem wedge_add_left (h h' : H) (g : L) : wedge q (h + h') g = wedge q h g + wedge q h' g := by
  rw [wedge, t2, map_add, wedge, wedge]
theorem wedge_add_right (h : H) (g g' : L) : wedge q h (g + g') = wedge q h g + wedge q h g' := by
  rw [wedge, t3, map_add, wedge, wedge]
theorem wedge_skew (h h' : H) : wedge q h (h' : L) = -wedge q h' (h : L) := by
  have hsum : wedge q (h + h') ((h + h' : H) : L) = 0 := wedge_self_eq_zero (h + h')
  rw [AddSubmonoid.coe_add, wedge_add_left, wedge_add_right, wedge_add_right,
    wedge_self_eq_zero, wedge_self_eq_zero, zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum
theorem qBraceExt_add (h h' : H) : qBraceExt q (h + h') = qBraceExt q h + qBraceExt q h' := by
  rw [qBraceExt, qBrace_add, map_add, qBraceExt, qBraceExt]
theorem qBraceExt_smul (r : R) (h : H) : qBraceExt q (r • h) = r • qBraceExt q h := by
  rw [qBraceExt, qBrace_smul, map_smul, qBraceExt]
theorem qBraceExt_neg (h : H) : qBraceExt q (-h) = -qBraceExt q h := by
  rw [qBraceExt, qBrace_neg, map_neg, qBraceExt]
theorem qBraceExt_nsmul (n : ℕ) (h : H) : qBraceExt q (n • h) = n • qBraceExt q h := by
  rw [qBraceExt, qBrace_nsmul, map_nsmul, qBraceExt]
theorem wedge_lie_left (h h' : H) (g : L) :
    wedge q ⁅h, h'⁆ g = wedge q h ⁅(h' : L), g⁆ - wedge q h' ⁅(h : L), g⁆ := by
  rw [wedge, t4, map_sub, wedge, wedge]
theorem wedge_lie_right (h : H) (g g' : L) :
    wedge q h ⁅g, g'⁆ =
      wedge q ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g - wedge q ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g' := by
  rw [wedge, t5, map_sub, wedge, wedge]
theorem bracket_wedge (h h' : H) (g g' : L) :
    ⁅wedge q h g, wedge q h' g'⁆ =
      wedge q ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆ := by
  rw [wedge, wedge, ← LieHom.map_lie, t6, wedge]
theorem bracket_qBraceExt_wedge (h' h : H) (g : L) :
    ⁅qBraceExt q h', wedge q h g⁆ = wedge q ⁅q • h', h⁆ g + wedge q h ⁅q • (h' : L), g⁆ := by
  rw [qBraceExt, wedge, ← LieHom.map_lie, t7, map_add, wedge, wedge]
theorem bracket_qBraceExt (h h' : H) :
    ⁅qBraceExt q h, qBraceExt q h'⁆ = wedge q (q • h) (q • (h' : L)) := by
  rw [qBraceExt, qBraceExt, ← LieHom.map_lie, t9, wedge]
theorem qBraceExt_lie (h : H) (g : L) :
    qBraceExt q ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ = q • wedge q h g := by
  rw [qBraceExt, t10, map_nsmul, wedge]

/-- The wedge and brace elements span `QExterior R q L H` as a Lie subalgebra. -/
theorem QExterior.lieSpan_eq_top :
    LieSubalgebra.lieSpan R (QExterior R q L H)
      ({y : QExterior R q L H | ∃ (h : H) (g : L), wedge q h g = y} ∪
        {y : QExterior R q L H | ∃ h : H, qBraceExt q h = y}) = ⊤ := by
  rw [eq_top_iff]; rintro y -; obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y
  have hx : x ∈ LieSubalgebra.lieSpan R (QTensor R q L H)
      ({x | ∃ (h : H) (g : L), tm q h g = x} ∪ {x | ∃ h : H, qBrace q h = x}) := by
    rw [QTensor.lieSpan_eq_top]; exact LieSubalgebra.mem_top x
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem _ hx => rcases hx with ⟨h, g, rfl⟩ | ⟨h, rfl⟩ <;>
    [exact LieSubalgebra.subset_lieSpan (Or.inl ⟨h, g, rfl⟩);
     exact LieSubalgebra.subset_lieSpan (Or.inr ⟨h, rfl⟩)]
  | zero => simp | add _ _ _ _ a b => rw [map_add]; exact LieSubalgebra.add_mem _ a b
  | smul r _ _ a => rw [map_smul]; exact LieSubalgebra.smul_mem _ r a
  | lie _ _ _ _ a b => rw [LieHom.map_lie]; exact LieSubalgebra.lie_mem _ a b

/-- Linear induction principle on `QExterior R q L H`. -/
@[elab_as_elim]
theorem QExterior.induction_on {p : QExterior R q L H → Prop}
    (wedge_mem : ∀ (h : H) (g : L), p (wedge q h g))
    (qBraceExt_mem : ∀ (h : H), p (qBraceExt q h))
    (zero_mem : p 0) (add_mem : ∀ x y, p x → p y → p (x + y))
    (smul_mem : ∀ (r : R) x, p x → p (r • x)) (y : QExterior R q L H) : p y :=
  let ⟨x, hx⟩ := qExteriorMk_surjective R q L H y
  hx ▸ QTensor.induction_on wedge_mem qBraceExt_mem (by simpa using zero_mem)
    (fun _ _ a b ↦ by rw [map_add]; exact add_mem _ _ a b)
    (fun r _ a ↦ by rw [map_smul]; exact smul_mem r _ a) x

/-- Two `R`-linear maps out of `QExterior R q L H` agreeing on all `wedge q h g` and (when
`0 < q`) all `qBraceExt q h` are equal. -/
theorem QExterior.linearMap_ext {M : Type uM} [AddCommGroup M] [Module R M]
    {f₁ f₂ : QExterior R q L H →ₗ[R] M}
    (hw : ∀ (h : H) (g : L), f₁ (wedge q h g) = f₂ (wedge q h g))
    (hbrace : 0 < q → ∀ h : H, f₁ (qBraceExt q h) = f₂ (qBraceExt q h)) : f₁ = f₂ := by
  ext y; refine QExterior.induction_on hw (fun h ↦ q_cases q (by rintro rfl; simp) (hbrace · h))
    (by simp) (fun _ _ a b ↦ by simp [a, b]) (fun _ _ a ↦ by simp [a]) y

/-- Two Lie algebra homomorphisms out of `QExterior R q L H` agreeing on all `wedge q h g` and
(when `0 < q`) all `qBraceExt q h` are equal. -/
theorem QExterior.hom_ext {M : Type uM} [LieRing M] [LieAlgebra R M]
    {f₁ f₂ : QExterior R q L H →ₗ⁅R⁆ M}
    (hw : ∀ (h : H) (g : L), f₁ (wedge q h g) = f₂ (wedge q h g))
    (hbrace : 0 < q → ∀ h : H, f₁ (qBraceExt q h) = f₂ (qBraceExt q h)) : f₁ = f₂ :=
  LieHom.ext fun y ↦ LinearMap.congr_fun (QExterior.linearMap_ext hw hbrace) y

/-- Factor a Lie homomorphism out of `QTensor R q L H` through `QExterior R q L H` when it kills
all diagonal tensors `tm q h (h : L)`. -/
noncomputable def qExteriorLiftOfQTensor {M : Type uM} [LieRing M] [LieAlgebra R M]
    (f : QTensor R q L H →ₗ⁅R⁆ M) (hf : ∀ h : H, f (tm q h (h : L)) = 0) :
    QExterior R q L H →ₗ⁅R⁆ M :=
  (qExteriorRelIdeal R q L H).liftQ f <| by
    rw [qExteriorRelIdeal, LieSubmodule.lieSpan_le]; rintro _ ⟨h, rfl⟩; exact hf h
@[simp, grind =] theorem qExteriorLiftOfQTensor_qExteriorMk {M : Type uM} [LieRing M]
    [LieAlgebra R M] (f : QTensor R q L H →ₗ⁅R⁆ M) (hf : ∀ h : H, f (tm q h (h : L)) = 0)
    (x : QTensor R q L H) : qExteriorLiftOfQTensor f hf (qExteriorMk R q L H x) = f x :=
  (qExteriorRelIdeal R q L H).liftQ_apply f _ x

/-- Universal property of `QExterior R q L H`: any assignment on `wedge` and `qBraceExt`
respecting `(1)`–`(11)` lifts to `QExterior R q L H →ₗ⁅R⁆ M`. -/
noncomputable def qExteriorLift {M : Type uM} [LieRing M] [LieAlgebra R M]
    (fw : H → L → M) (fbrace : H → M)
    (ht1a : ∀ (r : R) (h : H) (g : L), r • fw h g = fw (r • h) g)
    (ht1b : ∀ (r : R) (h : H) (g : L), r • fw h g = fw h (r • g))
    (ht2 : ∀ (h h' : H) (g : L), fw (h + h') g = fw h g + fw h' g)
    (ht3 : ∀ (h : H) (g g' : L), fw h (g + g') = fw h g + fw h g')
    (ht4 : ∀ (h h' : H) (g : L), fw ⁅h, h'⁆ g = fw h ⁅(h' : L), g⁆ - fw h' ⁅(h : L), g⁆)
    (ht5 : ∀ (h : H) (g g' : L), fw h ⁅g, g'⁆ =
      fw ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g - fw ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g')
    (ht6 : ∀ (h h' : H) (g g' : L),
      ⁅fw h g, fw h' g'⁆ = fw ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆)
    (ht7 : 0 < q → ∀ (h' h : H) (g : L),
      ⁅fbrace h', fw h g⁆ = fw ⁅q • h', h⁆ g + fw h ⁅q • (h' : L), g⁆)
    (ht8 : 0 < q → ∀ (r r' : R) (h h' : H),
      fbrace (r • h + r' • h') = r • fbrace h + r' • fbrace h')
    (ht9 : 0 < q → ∀ (h h' : H), ⁅fbrace h, fbrace h'⁆ = fw (q • h) (q • (h' : L)))
    (ht10 : 0 < q → ∀ (h : H) (g : L),
      fbrace ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ = q • fw h g)
    (ht11 : ∀ h : H, fw h (h : L) = 0) :
    QExterior R q L H →ₗ⁅R⁆ M :=
  qExteriorLiftOfQTensor
    (qTensorLift fw fbrace ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10)
    (fun h ↦ by simp [ht11 h])
@[simp, grind =] theorem qExteriorLift_wedge {M : Type uM} [LieRing M] [LieAlgebra R M]
    (fw : H → L → M) (fbrace : H → M)
    (ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11) (h : H) (g : L) :
    qExteriorLift fw fbrace ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11
      (wedge q h g) = fw h g := by
  rw [wedge, qExteriorLift, qExteriorLiftOfQTensor_qExteriorMk, qTensorLift_tm]
@[simp, grind =] theorem qExteriorLift_qBraceExt_of_pos {M : Type uM} [LieRing M] [LieAlgebra R M]
    (fw : H → L → M) (fbrace : H → M)
    (ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11) (hq : 0 < q) (h : H) :
    qExteriorLift fw fbrace ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11
      (qBraceExt q h) = fbrace h := by
  rw [qBraceExt, qExteriorLift, qExteriorLiftOfQTensor_qExteriorMk]
  exact qTensorLift_qBrace_of_pos _ _ _ _ _ _ _ _ _ _ _ _ _ hq h

/-- Universal property of `QExterior R 0 L H` (ordinary non-abelian exterior product). -/
noncomputable def qExteriorLiftZero {M : Type uM} [LieRing M] [LieAlgebra R M] (fw : H → L → M)
    (ht1a : ∀ (r : R) (h : H) (g : L), r • fw h g = fw (r • h) g)
    (ht1b : ∀ (r : R) (h : H) (g : L), r • fw h g = fw h (r • g))
    (ht2 : ∀ (h h' : H) (g : L), fw (h + h') g = fw h g + fw h' g)
    (ht3 : ∀ (h : H) (g g' : L), fw h (g + g') = fw h g + fw h g')
    (ht4 : ∀ (h h' : H) (g : L), fw ⁅h, h'⁆ g = fw h ⁅(h' : L), g⁆ - fw h' ⁅(h : L), g⁆)
    (ht5 : ∀ (h : H) (g g' : L), fw h ⁅g, g'⁆ =
      fw ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g - fw ⟨⁅g, (h : L)⁆, H.lie_mem h.2⟩ g')
    (ht6 : ∀ (h h' : H) (g g' : L),
      ⁅fw h g, fw h' g'⁆ = fw ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ ⁅(h' : L), g'⁆)
    (ht11 : ∀ h : H, fw h (h : L) = 0) :
    QExterior R 0 L H →ₗ⁅R⁆ M :=
  qExteriorLift (q := 0) fw (fun _ ↦ 0) ht1a ht1b ht2 ht3 ht4 ht5 ht6
    (by simp) (by simp) (by simp) (by simp) ht11
@[simp, grind =] theorem qExteriorLiftZero_wedge {M : Type uM} [LieRing M] [LieAlgebra R M]
    (fw : H → L → M) (ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht11) (h : H) (g : L) :
    qExteriorLiftZero fw ht1a ht1b ht2 ht3 ht4 ht5 ht6 ht11 (wedge 0 h g) = fw h g :=
  qExteriorLift_wedge fw (fun _ ↦ 0) ht1a ht1b ht2 ht3 ht4 ht5 ht6 _ _ _ _ ht11 h g

end QExteriorAPI

/-! ### 3. Functoriality of $q$-tensor and $q$-exterior products -/

section Functoriality

variable {R : Type uR} [CommRing R]
variable {L : Type uL} [LieRing L] [LieAlgebra R L]
variable {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
variable {L'' : Type uL''} [LieRing L''] [LieAlgebra R L'']

private def idealMapHom {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map f ≤ H') : H →ₗ⁅R⁆ H' where
  toFun h := ⟨f h, hH (LieIdeal.mem_map h.2)⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)
  map_lie' := Subtype.ext (LieHom.map_lie f _ _)

/-- Functorial map `QTensor R q L H →ₗ⁅R⁆ QTensor R q L' H'` induced by `f : L →ₗ⁅R⁆ L'` with
`H.map f ≤ H'`. -/
noncomputable def mapQTensor (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map f ≤ H') : QTensor R q L H →ₗ⁅R⁆ QTensor R q L' H' :=
  let im := idealMapHom hH
  qTensorLift (fun h g ↦ tm q (im h) (f g)) (fun h ↦ qBrace q (im h))
    (fun _ _ _ ↦ by rw [t1a, map_smul]) (fun _ _ _ ↦ by rw [t1b, map_smul])
    (fun _ _ _ ↦ by rw [← t2, map_add]) (fun _ _ _ ↦ by rw [← t3, map_add])
    (fun _ _ _ ↦ by rw [LieHom.map_lie, t4, LieHom.map_lie, LieHom.map_lie]; rfl)
    (fun _ _ _ ↦ by rw [LieHom.map_lie, t5]; congr 1 <;> congr 1 <;>
      exact Subtype.ext (LieHom.map_lie f _ _).symm)
    (fun _ _ _ _ ↦ by rw [t6]; congr 1 <;>
      [exact Subtype.ext (LieHom.map_lie f _ _).symm; exact (LieHom.map_lie f _ _).symm])
    (fun _ _ _ _ ↦ by rw [LieHom.map_lie, map_nsmul, t7, LieHom.map_lie, map_nsmul]; rfl)
    (fun _ _ _ _ _ ↦ by rw [map_add, map_smul, map_smul, t8])
    (fun _ _ _ ↦ by rw [t9, map_nsmul, map_nsmul]; rfl)
    (fun _ h g ↦ by
      rw [show im ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ =
        ⟨⁅(im h : L'), f g⁆, lie_mem_left R L' H' _ _ (im h).2⟩ from
          Subtype.ext (LieHom.map_lie f _ _), t10])

@[simp, grind =] theorem mapQTensor_tm (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map f ≤ H') (h : H) (g : L) :
    mapQTensor q hH (tm q h g) = tm q ⟨f h, hH (LieIdeal.mem_map h.2)⟩ (f g) := by
  dsimp [mapQTensor]; rw [qTensorLift_tm]; rfl
@[simp, grind =] theorem mapQTensor_qBrace (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map f ≤ H') (h : H) :
    mapQTensor q hH (qBrace q h) = qBrace q ⟨f h, hH (LieIdeal.mem_map h.2)⟩ :=
  q_cases q (by rintro rfl; simp) fun hq ↦ by
    dsimp [mapQTensor]; rw [qTensorLift_qBrace_of_pos (hq := hq)]; rfl
theorem mapQTensor_id (q : ℕ) (H : LieIdeal R L) (hH : H.map (LieHom.id : L →ₗ⁅R⁆ L) ≤ H) :
    mapQTensor q hH = LieHom.id :=
  QTensor.hom_ext (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
theorem mapQTensor_comp (q : ℕ) {f : L →ₗ⁅R⁆ L'} {f' : L' →ₗ⁅R⁆ L''}
    {H : LieIdeal R L} {H' : LieIdeal R L'} {H'' : LieIdeal R L''}
    (hH : H.map f ≤ H') (hH' : H'.map f' ≤ H'') (hcomp : H.map (f'.comp f) ≤ H'') :
    mapQTensor q hcomp = (mapQTensor q hH').comp (mapQTensor q hH) :=
  QTensor.hom_ext (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
theorem mapQTensor_surjective (q : ℕ) {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f)
    {H : LieIdeal R L} {H' : LieIdeal R L'} (hH : H.map f ≤ H') (hH' : H' ≤ H.map f) :
    Function.Surjective (mapQTensor q hH) := fun y ↦ by
  induction y using QTensor.induction_on with
  | tm_mem h' g' =>
    obtain ⟨h, hh⟩ := LieIdeal.mem_map_of_surjective hf (hH' h'.2); obtain ⟨g, rfl⟩ := hf g'
    exact ⟨tm q h g, by rw [mapQTensor_tm]; congr 1; exact Subtype.ext hh⟩
  | qBrace_mem h' =>
    obtain ⟨h, hh⟩ := LieIdeal.mem_map_of_surjective hf (hH' h'.2)
    exact ⟨qBrace q h, by rw [mapQTensor_qBrace]; congr 1; exact Subtype.ext hh⟩
  | zero_mem => exact ⟨0, map_zero _⟩
  | add_mem _ _ a b => obtain ⟨x, rfl⟩ := a; obtain ⟨z, rfl⟩ := b; exact ⟨x + z, map_add _ x z⟩
  | smul_mem r _ a => obtain ⟨x, rfl⟩ := a; exact ⟨r • x, map_smul _ r x⟩

private lemma ideal_map_symm_le {e : L ≃ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map e.toLieHom = H') : H'.map e.symm.toLieHom ≤ H := by
  rw [← hH, LieIdeal.map_le_iff_le_comap, LieIdeal.map_le_iff_le_comap]
  exact fun _ hx ↦ by simp [LieIdeal.mem_comap, hx]

/-- Equivalence of `q`-tensor products induced by a Lie equivalence `e : L ≃ₗ⁅R⁆ L'` mapping
`H` onto `H'`. -/
noncomputable def congrQTensor (q : ℕ) (e : L ≃ₗ⁅R⁆ L') {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map e.toLieHom = H') : QTensor R q L H ≃ₗ⁅R⁆ QTensor R q L' H' :=
  let fwd := mapQTensor q hH.le; let bwd := mapQTensor q (ideal_map_symm_le hH)
  { toLieHom := fwd, invFun := bwd
    left_inv := DFunLike.congr_fun <| QTensor.hom_ext (f₁ := bwd.comp fwd) (f₂ := LieHom.id)
      (fun _ _ ↦ by simp [fwd, bwd]) (fun _ _ ↦ by simp [fwd, bwd])
    right_inv := DFunLike.congr_fun <| QTensor.hom_ext (f₁ := fwd.comp bwd) (f₂ := LieHom.id)
      (fun _ _ ↦ by simp [fwd, bwd]) (fun _ _ ↦ by simp [fwd, bwd]) }

@[simp, grind =] theorem congrQTensor_tm (q : ℕ) (e : L ≃ₗ⁅R⁆ L') {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map e.toLieHom = H') (h : H) (g : L) :
    congrQTensor q e hH (tm q h g) = tm q ⟨e h, hH.le (LieIdeal.mem_map h.2)⟩ (e g) :=
  mapQTensor_tm q hH.le h g
@[simp, grind =] theorem congrQTensor_qBrace (q : ℕ) (e : L ≃ₗ⁅R⁆ L') {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map e.toLieHom = H') (h : H) :
    congrQTensor q e hH (qBrace q h) = qBrace q ⟨e h, hH.le (LieIdeal.mem_map h.2)⟩ :=
  mapQTensor_qBrace q hH.le h

/-- Functorial map `QExterior R q L H →ₗ⁅R⁆ QExterior R q L' H'` induced by `f : L →ₗ⁅R⁆ L'`
with `H.map f ≤ H'`. -/
noncomputable def mapQExterior (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map f ≤ H') : QExterior R q L H →ₗ⁅R⁆ QExterior R q L' H' :=
  qExteriorLiftOfQTensor ((qExteriorMk R q L' H').comp (mapQTensor q hH)) fun h ↦ by
    rw [LieHom.comp_apply, mapQTensor_tm, qExteriorMk_tm]
    exact wedge_self_eq_zero ⟨f h, hH (LieIdeal.mem_map h.2)⟩

@[simp, grind =] theorem mapQExterior_qExteriorMk (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map f ≤ H') (x : QTensor R q L H) :
    mapQExterior q hH (qExteriorMk R q L H x) = qExteriorMk R q L' H' (mapQTensor q hH x) :=
  qExteriorLiftOfQTensor_qExteriorMk _ _ x
@[simp, grind =] theorem mapQExterior_wedge (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map f ≤ H') (h : H) (g : L) :
    mapQExterior q hH (wedge q h g) = wedge q ⟨f h, hH (LieIdeal.mem_map h.2)⟩ (f g) := by
  rw [wedge, mapQExterior_qExteriorMk, mapQTensor_tm, qExteriorMk_tm]
@[simp, grind =] theorem mapQExterior_qBraceExt (q : ℕ) {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map f ≤ H') (h : H) :
    mapQExterior q hH (qBraceExt q h) = qBraceExt q ⟨f h, hH (LieIdeal.mem_map h.2)⟩ := by
  rw [qBraceExt, mapQExterior_qExteriorMk, mapQTensor_qBrace, qExteriorMk_qBrace]
theorem mapQExterior_id (q : ℕ) (H : LieIdeal R L) (hH : H.map (LieHom.id : L →ₗ⁅R⁆ L) ≤ H) :
    mapQExterior q hH = LieHom.id :=
  QExterior.hom_ext (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
theorem mapQExterior_comp (q : ℕ) {f : L →ₗ⁅R⁆ L'} {f' : L' →ₗ⁅R⁆ L''}
    {H : LieIdeal R L} {H' : LieIdeal R L'} {H'' : LieIdeal R L''}
    (hH : H.map f ≤ H') (hH' : H'.map f' ≤ H'') (hcomp : H.map (f'.comp f) ≤ H'') :
    mapQExterior q hcomp = (mapQExterior q hH').comp (mapQExterior q hH) :=
  QExterior.hom_ext (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
theorem mapQExterior_surjective (q : ℕ) {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f)
    {H : LieIdeal R L} {H' : LieIdeal R L'} (hH : H.map f ≤ H') (hH' : H' ≤ H.map f) :
    Function.Surjective (mapQExterior q hH) := fun y' ↦ by
  obtain ⟨x', rfl⟩ := qExteriorMk_surjective R q L' H' y'
  obtain ⟨x, rfl⟩ := mapQTensor_surjective q hf hH hH' x'
  exact ⟨qExteriorMk R q L H x, mapQExterior_qExteriorMk q hH x⟩

/-- Equivalence of `q`-exterior products induced by a Lie equivalence `e : L ≃ₗ⁅R⁆ L'` mapping
`H` onto `H'`. -/
noncomputable def congrQExterior (q : ℕ) (e : L ≃ₗ⁅R⁆ L') {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map e.toLieHom = H') : QExterior R q L H ≃ₗ⁅R⁆ QExterior R q L' H' :=
  let fwd := mapQExterior q hH.le; let bwd := mapQExterior q (ideal_map_symm_le hH)
  { toLieHom := fwd, invFun := bwd
    left_inv := DFunLike.congr_fun <| QExterior.hom_ext (f₁ := bwd.comp fwd) (f₂ := LieHom.id)
      (fun _ _ ↦ by simp [fwd, bwd]) (fun _ _ ↦ by simp [fwd, bwd])
    right_inv := DFunLike.congr_fun <| QExterior.hom_ext (f₁ := fwd.comp bwd) (f₂ := LieHom.id)
      (fun _ _ ↦ by simp [fwd, bwd]) (fun _ _ ↦ by simp [fwd, bwd]) }

@[simp, grind =] theorem congrQExterior_wedge (q : ℕ) (e : L ≃ₗ⁅R⁆ L') {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map e.toLieHom = H') (h : H) (g : L) :
    congrQExterior q e hH (wedge q h g) = wedge q ⟨e h, hH.le (LieIdeal.mem_map h.2)⟩ (e g) :=
  mapQExterior_wedge q hH.le h g
@[simp, grind =] theorem congrQExterior_qBraceExt (q : ℕ) (e : L ≃ₗ⁅R⁆ L') {H : LieIdeal R L}
    {H' : LieIdeal R L'} (hH : H.map e.toLieHom = H') (h : H) :
    congrQExterior q e hH (qBraceExt q h) = qBraceExt q ⟨e h, hH.le (LieIdeal.mem_map h.2)⟩ :=
  mapQExterior_qBraceExt q hH.le h

end Functoriality

/-! ### 4. Ideal $H \#_q L$ and canonical homomorphisms $\xi^\otimes, \xi^\wedge$ (`Lemma 2.4`) -/

/-- The Lie ideal `H #_q L` of `L` generated by `[h, g]` and `q • h` for `h ∈ H` and `g ∈ L`. -/
def qHash (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : LieIdeal R L where
  __ := Submodule.span R
    ({x : L | ∃ (h : H) (g : L), ⁅(h : L), g⁆ = x} ∪ {x : L | ∃ h : H, q • (h : L) = x})
  lie_mem {x y} hy := by
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨h, g, rfl⟩ | ⟨h, rfl⟩
      · rw [leibniz_lie]
        exact Submodule.add_mem _
          (Submodule.subset_span (Or.inl ⟨⟨⁅x, (h : L)⁆, H.lie_mem h.2⟩, g, rfl⟩))
          (Submodule.subset_span (Or.inl ⟨h, ⁅x, g⁆, rfl⟩))
      · rw [← Nat.cast_smul_eq_nsmul R, lie_smul, Nat.cast_smul_eq_nsmul]
        exact Submodule.subset_span (Or.inr ⟨⟨⁅x, (h : L)⁆, H.lie_mem h.2⟩, rfl⟩)
    | zero => simp | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ r ih

theorem qHash_toSubmodule (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    (qHash R q L H).toSubmodule = Submodule.span R
      ({x : L | ∃ (h : H) (g : L), ⁅(h : L), g⁆ = x} ∪ {x : L | ∃ h : H, q • (h : L) = x}) := by
  rfl
theorem qHash_le_ideal (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : qHash R q L H ≤ H := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, qHash_toSubmodule, Submodule.span_le]
  rintro x (⟨h, _, rfl⟩ | ⟨h, rfl⟩) <;>
    [exact lie_mem_left R L H _ _ h.2; exact H.toSubmodule.nsmul_mem h.2 q]
@[simp, grind =] theorem qHash_zero_top (R : Type uR) [CommRing R] (L : Type uL)
    [LieRing L] [LieAlgebra R L] : qHash R 0 L ⊤ = derivedSeries R L 1 := by
  rw [← LieSubmodule.toSubmodule_inj, show (derivedSeries R L 1).toSubmodule =
    ↑(derivedSeries R L 1) from rfl, qHash_toSubmodule, coe_derivedSeries_one_eq,
    le_antisymm_iff, Submodule.span_le, Submodule.span_le]
  exact ⟨fun _ h ↦ h.elim (fun ⟨h, g, e⟩ ↦ e ▸ Submodule.subset_span ⟨(h : L), g, rfl⟩)
      (fun ⟨_, e⟩ ↦ by simp [← e]),
    fun _ ⟨a, b, h⟩ ↦ h ▸ Submodule.subset_span (Or.inl ⟨⟨a, trivial⟩, b, rfl⟩)⟩

/-- Canonical Lie algebra homomorphism `ξ^⊗ : QTensor R q L H →ₗ⁅R⁆ L` sending `h ⊗ g ↦ [h, g]`
and `{h} ↦ q • h`. -/
noncomputable def xiTensor (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : QTensor R q L H →ₗ⁅R⁆ L :=
  qTensorLift (fun h g ↦ ⁅(h : L), g⁆) (fun h ↦ q • (h : L))
    (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_lie]) (fun _ _ _ ↦ by rw [lie_smul])
    (fun _ _ _ ↦ by rw [AddSubmonoid.coe_add, add_lie]) (fun _ _ _ ↦ by rw [lie_add])
    (fun _ _ _ ↦ by rw [coe_bracket_ideal, leibniz_lie]; abel)
    (fun h g g' ↦ by
      rw [leibniz_lie, ← lie_skew (h : L) g, ← lie_skew (h : L) g', neg_lie, lie_neg,
        ← lie_skew g ⁅g', (h : L)⁆]; abel)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by rw [coe_bracket_ideal, coe_nsmul_ideal, leibniz_lie])
    (fun _ r r' h h' ↦ by
      change q • (r • (h : L) + r' • (h' : L)) = r • (q • (h : L)) + r' • (q • (h' : L))
      simp only [smul_add, ← Nat.cast_smul_eq_nsmul R, smul_comm (q : R)])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Canonical Lie algebra homomorphism `ξ^∧ : QExterior R q L H →ₗ⁅R⁆ L` factoring `xiTensor`. -/
noncomputable def xiExterior (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) : QExterior R q L H →ₗ⁅R⁆ L :=
  qExteriorLiftOfQTensor (xiTensor R q L H) fun h ↦ by
    dsimp [xiTensor]; rw [qTensorLift_tm, lie_self]

section LemmaXiAPI

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L]
variable {L' : Type uL'} [LieRing L'] [LieAlgebra R L']

theorem lie_mem_qHash {H : LieIdeal R L} (h : H) (g : L) : ⁅(h : L), g⁆ ∈ qHash R q L H :=
  Submodule.subset_span (Or.inl ⟨h, g, rfl⟩)
theorem nsmul_mem_qHash {H : LieIdeal R L} (h : H) : q • (h : L) ∈ qHash R q L H :=
  Submodule.subset_span (Or.inr ⟨h, rfl⟩)
theorem qHash_le_iff {H I : LieIdeal R L} :
    qHash R q L H ≤ I ↔
      (∀ (h : H) (g : L), ⁅(h : L), g⁆ ∈ I) ∧ (∀ h : H, q • (h : L) ∈ I) := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, qHash_toSubmodule, Submodule.span_le]
  exact ⟨fun hle ↦ ⟨fun h g ↦ hle (Or.inl ⟨h, g, rfl⟩), fun h ↦ hle (Or.inr ⟨h, rfl⟩)⟩,
    fun ⟨h₁, h₂⟩ _ hx ↦ hx.elim (fun ⟨h, g, h'⟩ ↦ h' ▸ h₁ h g) (fun ⟨h, h'⟩ ↦ h' ▸ h₂ h)⟩
theorem qHash_map_le {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map f ≤ H') : (qHash R q L H).map f ≤ qHash R q L' H' := by
  rw [LieIdeal.map_le_iff_le_comap, qHash_le_iff]
  refine ⟨fun h g ↦ ?_, fun h ↦ ?_⟩
  · rw [LieIdeal.mem_comap, LieHom.map_lie]
    exact lie_mem_qHash ⟨f h, hH (LieIdeal.mem_map h.2)⟩ (f g)
  · rw [LieIdeal.mem_comap, map_nsmul]; exact nsmul_mem_qHash ⟨f h, hH (LieIdeal.mem_map h.2)⟩
theorem qHash_map_eq {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f)
    {H : LieIdeal R L} {H' : LieIdeal R L'} (hH : H.map f ≤ H') (hH' : H' ≤ H.map f) :
    (qHash R q L H).map f = qHash R q L' H' := by
  refine le_antisymm (qHash_map_le hH) (qHash_le_iff.mpr ⟨fun h' g' ↦ ?_, fun h' ↦ ?_⟩)
  · obtain ⟨h, hh⟩ := LieIdeal.mem_map_of_surjective hf (hH' h'.2); obtain ⟨g, rfl⟩ := hf g'
    rw [← hh, ← LieHom.map_lie]; exact LieIdeal.mem_map (lie_mem_qHash h g)
  · obtain ⟨h, hh⟩ := LieIdeal.mem_map_of_surjective hf (hH' h'.2)
    rw [← hh, ← map_nsmul]; exact LieIdeal.mem_map (nsmul_mem_qHash h)

@[simp, grind =] theorem xiTensor_tm {H : LieIdeal R L} (h : H) (g : L) :
    xiTensor R q L H (tm q h g) = ⁅(h : L), g⁆ :=
  qTensorLift_tm _ _ _ _ _ _ _ _ _ _ _ _ _ h g
@[simp, grind =] theorem xiTensor_qBrace {H : LieIdeal R L} (h : H) :
    xiTensor R q L H (qBrace q h) = q • (h : L) :=
  q_cases q (by rintro rfl; simp) fun hq ↦
    qTensorLift_qBrace_of_pos _ _ _ _ _ _ _ _ _ _ _ _ _ hq h
@[simp, grind =] theorem xiExterior_qExteriorMk {H : LieIdeal R L} (x : QTensor R q L H) :
    xiExterior R q L H (qExteriorMk R q L H x) = xiTensor R q L H x :=
  qExteriorLiftOfQTensor_qExteriorMk _ _ x
@[simp, grind =] theorem xiExterior_wedge {H : LieIdeal R L} (h : H) (g : L) :
    xiExterior R q L H (wedge q h g) = ⁅(h : L), g⁆ := by
  rw [wedge, xiExterior_qExteriorMk, xiTensor_tm]
@[simp, grind =] theorem xiExterior_qBraceExt {H : LieIdeal R L} (h : H) :
    xiExterior R q L H (qBraceExt q h) = q • (h : L) := by
  rw [qBraceExt, xiExterior_qExteriorMk, xiTensor_qBrace]

theorem xiTensor_comp_mapQTensor {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map f ≤ H') :
    (xiTensor R q L' H').comp (mapQTensor q hH) = f.comp (xiTensor R q L H) :=
  QTensor.hom_ext (fun _ _ ↦ by simp [LieHom.map_lie]) (fun _ _ ↦ by simp [map_nsmul])
theorem xiExterior_comp_mapQExterior {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'}
    (hH : H.map f ≤ H') :
    (xiExterior R q L' H').comp (mapQExterior q hH) = f.comp (xiExterior R q L H) :=
  QExterior.hom_ext (fun _ _ ↦ by simp [LieHom.map_lie]) (fun _ _ ↦ by simp [map_nsmul])

theorem xiTensor_mem_qHash {H : LieIdeal R L} (x : QTensor R q L H) :
    xiTensor R q L H x ∈ qHash R q L H := by
  induction x using QTensor.induction_on with
  | tm_mem h g => rw [xiTensor_tm]; exact lie_mem_qHash h g
  | qBrace_mem h => rw [xiTensor_qBrace]; exact nsmul_mem_qHash h
  | zero_mem => simp | add_mem _ _ a b => rw [map_add]; exact (qHash R q L H).add_mem a b
  | smul_mem r _ a => rw [map_smul]; exact (qHash R q L H).smul_mem r a
theorem xiTensor_mem_ideal {H : LieIdeal R L} (x : QTensor R q L H) : xiTensor R q L H x ∈ H :=
  qHash_le_ideal R q L H (xiTensor_mem_qHash x)
theorem xiExterior_mem_qHash {H : LieIdeal R L} (y : QExterior R q L H) :
    xiExterior R q L H y ∈ qHash R q L H := by
  obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y
  rw [xiExterior_qExteriorMk]; exact xiTensor_mem_qHash x
theorem xiExterior_mem_ideal {H : LieIdeal R L} (y : QExterior R q L H) :
    xiExterior R q L H y ∈ H :=
  qHash_le_ideal R q L H (xiExterior_mem_qHash y)

private lemma range_eq_qHash_of {M : Type uM} [LieRing M] [LieAlgebra R M] {H : LieIdeal R L}
    (ξ : M →ₗ⁅R⁆ L) (hmem : ∀ x, ξ x ∈ qHash R q L H)
    (htm : ∀ (h : H) (g : L), ∃ x, ξ x = ⁅(h : L), g⁆)
    (hbr : ∀ h : H, ∃ x, ξ x = q • (h : L)) :
    ξ.range = (qHash R q L H).toLieSubalgebra := by
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ hmem x) ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, LieIdeal.toLieSubalgebra_toSubmodule,
    qHash_toSubmodule, Submodule.span_le]
  rintro _ (⟨h, g, rfl⟩ | ⟨h, rfl⟩) <;> [exact htm h g; exact hbr h]
theorem xiTensor_range_eq_qHash {H : LieIdeal R L} :
    (xiTensor R q L H).range = (qHash R q L H).toLieSubalgebra :=
  range_eq_qHash_of _ xiTensor_mem_qHash (fun h g ↦ ⟨tm q h g, xiTensor_tm h g⟩)
    (fun h ↦ ⟨qBrace q h, xiTensor_qBrace h⟩)
theorem xiExterior_range_eq_qHash {H : LieIdeal R L} :
    (xiExterior R q L H).range = (qHash R q L H).toLieSubalgebra :=
  range_eq_qHash_of _ xiExterior_mem_qHash (fun h g ↦ ⟨wedge q h g, xiExterior_wedge h g⟩)
    (fun h ↦ ⟨qBraceExt q h, xiExterior_qBraceExt h⟩)
theorem xiTensor_surjective_iff_qHash_eq_top {H : LieIdeal R L} :
    Function.Surjective (xiTensor R q L H) ↔ qHash R q L H = ⊤ := by
  rw [← LieHom.range_eq_top, xiTensor_range_eq_qHash]; simp [SetLike.ext_iff]
theorem xiExterior_surjective_iff_qHash_eq_top {H : LieIdeal R L} :
    Function.Surjective (xiExterior R q L H) ↔ qHash R q L H = ⊤ := by
  rw [← LieHom.range_eq_top, xiExterior_range_eq_qHash]; simp [SetLike.ext_iff]

private noncomputable def xiH {H : LieIdeal R L} : QTensor R q L H →ₗ[R] H where
  toFun x := ⟨xiTensor R q L H x, xiTensor_mem_ideal x⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
private lemma xiH_tm {H : LieIdeal R L} (h : H) (g : L) :
    xiH (tm (R := R) q h g) = ⟨⁅(h : L), g⁆, lie_mem_left R L H _ _ h.2⟩ :=
  Subtype.ext (xiTensor_tm h g)
private lemma xiH_qBrace {H : LieIdeal R L} (h : H) :
    xiH (qBrace (R := R) q h) = q • h := Subtype.ext (by dsimp [xiH]; rw [xiTensor_qBrace])

private lemma bracket_qBrace_eq_qBrace_lie {H : LieIdeal R L} (h : H) (y : QTensor R q L H) :
    ⁅qBrace q h, y⁆ = qBrace q ⟨⁅(h : L), xiTensor R q L H y⁆, lie_mem_left R L H _ _ h.2⟩ := by
  induction y using QTensor.induction_on generalizing h with
  | tm_mem h' g' =>
    rw [xiTensor_tm, t10, t7, nsmul_lie h h' q, nsmul_lie (h : L) g' q, tm_nsmul_left,
      tm_nsmul_right, ← smul_add, show tm q ⁅h, h'⁆ g' + tm q h' ⁅(h : L), g'⁆ =
        tm q h ⁅(h' : L), g'⁆ by rw [t4, sub_add_cancel]]
  | qBrace_mem _ => rw [xiTensor_qBrace, t9, tm_nsmul_left (q := q), ← t10]
  | zero_mem =>
    rw [lie_zero, map_zero, show (⟨⁅(h : L), (0 : L)⁆, lie_mem_left R L H _ _ h.2⟩ : H) = 0 from
      Subtype.ext (lie_zero _), qBrace_zero]
  | add_mem _ _ a b =>
    rw [lie_add, map_add, a h, b h, ← qBrace_add]
    exact congrArg (qBrace q) (Subtype.ext (lie_add (h : L) _ _).symm)
  | smul_mem _ _ a =>
    rw [lie_smul, map_smul, a h, ← qBrace_smul]
    exact congrArg (qBrace q) (Subtype.ext (lie_smul _ (h : L) _).symm)

/-- Identity `{ξ^⊗(x)} = q • x` from Lemma 2.4(ii), holding uniformly for all `q : ℕ`. -/
@[simp, grind =] theorem qBrace_xiTensor {H : LieIdeal R L} (x : QTensor R q L H) :
    qBrace q ⟨xiTensor R q L H x, xiTensor_mem_ideal x⟩ = q • x := by
  change qBrace q (xiH x) = q • x
  induction x using QTensor.induction_on with
  | tm_mem h g => rw [xiH_tm, t10]
  | qBrace_mem h => rw [xiH_qBrace, qBrace_nsmul]
  | zero_mem => simp
  | add_mem a b ha hb => rw [map_add, qBrace_add, ha, hb, smul_add]
  | smul_mem r a ha => rw [map_smul, qBrace_smul, ha, smul_comm]

/-- Identity `{ξ^∧(x)} = q • x` from Lemma 2.4(ii), holding uniformly for all `q : ℕ`. -/
@[simp, grind =] theorem qBrace_xiExterior {H : LieIdeal R L} (y : QExterior R q L H) :
    qBraceExt q ⟨xiExterior R q L H y, xiExterior_mem_ideal y⟩ = q • y := by
  obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y
  rw [qBraceExt, ← map_nsmul, ← qBrace_xiTensor x]
  exact congrArg (fun z ↦ qExteriorMk R q L H (qBrace q z))
    (Subtype.ext (xiExterior_qExteriorMk x))

end LemmaXiAPI

/-! ### 5. Lie actions and $q$-crossed module structures (`Proposition 2.6`) -/

private def TangentLie (M : Type uM) : Type uM := M × M

namespace TangentLie

private def mk {M : Type uM} (a b : M) : TangentLie M := (a, b)
private def fst {M : Type uM} (x : TangentLie M) : M := Prod.fst x
private def snd {M : Type uM} (x : TangentLie M) : M := Prod.snd x

@[ext] private lemma ext {M : Type uM} {x y : TangentLie M}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := Prod.ext h₁ h₂
@[simp] private lemma mk_fst {M : Type uM} (a b : M) : (mk a b).fst = a := rfl
@[simp] private lemma mk_snd {M : Type uM} (a b : M) : (mk a b).snd = b := rfl

variable {R : Type uR} [CommRing R] {M : Type uM} [LieRing M] [LieAlgebra R M]

private instance : AddCommGroup (TangentLie M) := inferInstanceAs (AddCommGroup (M × M))
private instance : Module R (TangentLie M) := inferInstanceAs (Module R (M × M))
private instance : Bracket (TangentLie M) (TangentLie M) :=
  ⟨fun x y ↦ mk (⁅x.fst, y.snd⁆ + ⁅x.snd, y.fst⁆) ⁅x.snd, y.snd⁆⟩

@[simp] private lemma add_fst (x y : TangentLie M) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma add_snd (x y : TangentLie M) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma sub_fst (x y : TangentLie M) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma smul_fst (r : R) (x : TangentLie M) : (r • x).fst = r • x.fst := rfl
@[simp] private lemma smul_snd (r : R) (x : TangentLie M) : (r • x).snd = r • x.snd := rfl
@[simp] private lemma bracket_fst (x y : TangentLie M) :
    ⁅x, y⁆.fst = ⁅x.fst, y.snd⁆ + ⁅x.snd, y.fst⁆ := rfl
@[simp] private lemma bracket_snd (x y : TangentLie M) : ⁅x, y⁆.snd = ⁅x.snd, y.snd⁆ := rfl
@[simp] private lemma nsmul_fst (n : ℕ) (x : TangentLie M) : (n • x).fst = n • x.fst := by
  induction n with | zero => rfl | succ _ ih => simp [succ_nsmul, ih]
@[simp] private lemma nsmul_snd (n : ℕ) (x : TangentLie M) : (n • x).snd = n • x.snd := by
  induction n with | zero => rfl | succ _ ih => simp [succ_nsmul, ih]

private instance : LieRing (TangentLie M) where
  add_lie _ _ _ := by ext <;> simp [add_lie]; abel
  lie_add _ _ _ := by ext <;> simp [lie_add]; abel
  lie_self x := ext
    (by rw [bracket_fst, ← lie_skew x.snd x.fst, add_neg_cancel]; rfl) (lie_self _)
  leibniz_lie x y z := ext (by
    simp only [bracket_fst, bracket_snd, add_fst]
    rw [lie_add, lie_add, add_lie, leibniz_lie x.fst y.snd z.snd,
      leibniz_lie x.snd y.fst z.snd, leibniz_lie x.snd y.snd z.fst]; abel) (leibniz_lie _ _ _)

private instance : LieAlgebra R (TangentLie M) where
  lie_smul _ _ _ := by ext <;> simp [lie_smul, smul_add]

private def sndHom : TangentLie M →ₗ⁅R⁆ M where
  toFun x := x.snd; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl

private def toLieDerivation (Φ : M →ₗ⁅R⁆ TangentLie M)
    (hΦ : (sndHom (R := R) (M := M)).comp Φ = LieHom.id) : LieDerivation R M M where
  toFun x := (Φ x).fst
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl
  leibniz' a b := by
    change (Φ ⁅a, b⁆).fst = ⁅a, (Φ b).fst⁆ - ⁅b, (Φ a).fst⁆
    rw [Φ.map_lie, bracket_fst, show (Φ a).snd = a from DFunLike.congr_fun hΦ a,
      show (Φ b).snd = b from DFunLike.congr_fun hΦ b, ← lie_skew b (Φ a).fst,
      sub_neg_eq_add, add_comm]

end TangentLie

section Prop26TensorHelpers

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L] {H : LieIdeal R L}

private def adH (g' : L) : H →ₗ[R] H where
  toFun h := ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩
  map_add' _ _ := Subtype.ext (lie_add g' _ _)
  map_smul' _ _ := Subtype.ext (lie_smul _ g' _)

private lemma adH_coe (g' : L) (h : H) : (adH g' h : L) = ⁅g', (h : L)⁆ := rfl
private lemma adH_lie (g' : L) (h₁ h₂ : H) :
    adH g' ⁅h₁, h₂⁆ = ⁅adH g' h₁, h₂⁆ + ⁅h₁, adH g' h₂⁆ := by
  ext; rw [adH_coe, AddSubmonoid.coe_add, coe_bracket_ideal, coe_bracket_ideal, coe_bracket_ideal]
  exact leibniz_lie g' (h₁ : L) (h₂ : L)
private lemma adH_bracket_right (g' a : L) (h : H) :
    adH g' ⟨⁅a, (h : L)⁆, H.lie_mem h.2⟩ = ⟨⁅⁅g', a⁆, (h : L)⁆, H.lie_mem h.2⟩ +
      ⟨⁅a, (adH g' h : L)⁆, H.lie_mem (adH g' h).2⟩ := Subtype.ext (leibniz_lie g' a (h : L))
private lemma adH_bracket_left (g' : L) (h : H) (a : L) :
    adH g' ⟨⁅(h : L), a⁆, lie_mem_left R L H _ _ h.2⟩ =
      ⟨⁅(adH g' h : L), a⁆, lie_mem_left R L H _ _ (adH g' h).2⟩ +
        ⟨⁅(h : L), ⁅g', a⁆⁆, lie_mem_left R L H _ _ h.2⟩ := Subtype.ext (leibniz_lie g' (h : L) a)

private noncomputable def qTensorTangentHom (g' : L) :
    QTensor R q L H →ₗ⁅R⁆ TangentLie (QTensor R q L H) :=
  let d0 (h : H) (g : L) : QTensor R q L H := tm q (adH g' h) g + tm q h ⁅g', g⁆
  qTensorLift (fun h g ↦ TangentLie.mk (d0 h g) (tm q h g))
    (fun h ↦ TangentLie.mk (qBrace q (adH g' h)) (qBrace q h))
    (fun _ _ _ ↦ by ext <;> simp [d0, smul_add, t1a])
    (fun _ _ _ ↦ by ext <;> simp [d0, smul_add, t1b, lie_smul])
    (fun _ _ _ ↦ by ext <;> simp [d0, t2]; abel)
    (fun _ _ _ ↦ by ext <;> simp [d0, lie_add, t3]; abel)
    (fun h₁ h₂ g ↦ TangentLie.ext (by
      simp only [d0, TangentLie.mk_fst, TangentLie.sub_fst, adH_lie, t2,
        t4 (adH g' h₁) h₂ g, t4 h₁ (adH g' h₂) g, t4 h₁ h₂ ⁅g', g⁆, adH_coe,
        leibniz_lie g' (h₁ : L) g, leibniz_lie g' (h₂ : L) g, t3]; abel) (t4 h₁ h₂ g))
    (fun h g₁ g₂ ↦ TangentLie.ext (by
      simp only [d0, TangentLie.mk_fst, TangentLie.sub_fst, leibniz_lie g' g₁ g₂, t3,
        adH_bracket_right, t2, t5 (adH g' h) g₁ g₂, t5 h ⁅g', g₁⁆ g₂, t5 h g₁ ⁅g', g₂⁆]; abel)
      (t5 h g₁ g₂))
    (fun h₁ h₂ g₁ g₂ ↦ TangentLie.ext (by
      simp only [d0, TangentLie.mk_fst, TangentLie.mk_snd, TangentLie.bracket_fst, add_lie,
        lie_add, t6, adH_bracket_left, t2, leibniz_lie g' (h₂ : L) g₂, t3, adH_coe])
      (t6 h₁ h₂ g₁ g₂))
    (fun _ h' h g ↦ TangentLie.ext (by
      simp only [d0, TangentLie.mk_fst, TangentLie.mk_snd, TangentLie.bracket_fst,
        TangentLie.add_fst, lie_add, t7, adH_lie, map_nsmul, t2,
        leibniz_lie g' (q • (h' : L)) g, t3, show q • (adH g' h' : L) = ⁅g', q • (h' : L)⁆ by
          simp only [adH_coe, ← Nat.cast_smul_eq_nsmul R, lie_smul]]; abel) (t7 h' h g))
    (fun _ _ _ _ _ ↦ by ext <;> simp [t8])
    (fun _ h₁ h₂ ↦ TangentLie.ext (by
      simp [d0, t9, show ⁅g', q • (h₂ : L)⁆ = q • (adH g' h₂ : L) by
        simp only [adH_coe, ← Nat.cast_smul_eq_nsmul R, lie_smul]]) (t9 h₁ h₂))
    (fun _ h g ↦ TangentLie.ext (by
      simp only [TangentLie.nsmul_fst, TangentLie.mk_fst, d0]
      rw [adH_bracket_left, qBrace_add, t10, t10, smul_add]) (by simp [t10]))

private noncomputable def qTensorActDeriv (g' : L) :
    LieDerivation R (QTensor R q L H) (QTensor R q L H) :=
  TangentLie.toLieDerivation (qTensorTangentHom g') <| QTensor.hom_ext
    (fun h g ↦ by
      change (qTensorTangentHom g' (tm q h g)).snd = _
      dsimp [qTensorTangentHom]; rw [qTensorLift_tm]; rfl)
    (fun hq h ↦ by
      change (qTensorTangentHom g' (qBrace q h)).snd = _
      dsimp [qTensorTangentHom]; rw [qTensorLift_qBrace_of_pos (hq := hq)]; rfl)
private lemma qTensorActDeriv_tm (g' : L) (h : H) (g : L) :
    qTensorActDeriv (R := R) (q := q) g' (tm q h g) = tm q (adH g' h) g + tm q h ⁅g', g⁆ := by
  change (qTensorTangentHom g' (tm q h g)).fst = _
  dsimp [qTensorTangentHom]; rw [qTensorLift_tm]; rfl
private lemma qTensorActDeriv_qBrace (g' : L) (h : H) :
    qTensorActDeriv (R := R) (q := q) g' (qBrace q h) = qBrace q (adH g' h) :=
  q_cases q (by rintro rfl; simp [adH]) fun hq ↦ by
    change (qTensorTangentHom g' (qBrace q h)).fst = _
    dsimp [qTensorTangentHom]; rw [qTensorLift_qBrace_of_pos (hq := hq)]; rfl
private lemma ad_apply_eq {M : Type uM} [LieRing M] [LieAlgebra R M] (x y : M) :
    LieDerivation.ad R M x y = ⁅x, y⁆ := by
  rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply]; rfl

end Prop26TensorHelpers

/-- Lie action of `L` on `QTensor R q L H` by derivations (`Proposition 2.6`). -/
noncomputable def qTensorAct (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    L →ₗ⁅R⁆ LieDerivation R (QTensor R q L H) (QTensor R q L H) where
  toFun g' := qTensorActDeriv g'
  map_add' g₁ g₂ := LieDerivation.ext_of_lieSpan_eq_top _ QTensor.lieSpan_eq_top <| by
    have had (h : H) : adH (g₁ + g₂) h = adH g₁ h + adH g₂ h := Subtype.ext (add_lie g₁ g₂ _)
    rintro _ (⟨h, g, rfl⟩ | ⟨h, rfl⟩)
    · simp only [LieDerivation.add_apply, qTensorActDeriv_tm, had, t2, add_lie, t3]; abel
    · simp only [LieDerivation.add_apply, qTensorActDeriv_qBrace, had, qBrace_add]
  map_smul' r g' := LieDerivation.ext_of_lieSpan_eq_top _ QTensor.lieSpan_eq_top <| by
    have had (h : H) : adH (r • g') h = r • adH g' h := Subtype.ext (smul_lie r g' _)
    rintro _ (⟨h, g, rfl⟩ | ⟨h, rfl⟩)
    · simp only [RingHom.id_apply, LieDerivation.smul_apply, qTensorActDeriv_tm, had, ← t1a,
        smul_lie, ← t1b, smul_add]
    · simp only [RingHom.id_apply, LieDerivation.smul_apply, qTensorActDeriv_qBrace, had,
        qBrace_smul]
  map_lie' {g₁ g₂} := LieDerivation.ext_of_lieSpan_eq_top _ QTensor.lieSpan_eq_top <| by
    have had (h : H) : adH ⁅g₁, g₂⁆ h = adH g₁ (adH g₂ h) - adH g₂ (adH g₁ h) :=
      Subtype.ext (eq_sub_of_add_eq (leibniz_lie g₁ g₂ (h : L)).symm)
    rintro _ (⟨h, g, rfl⟩ | ⟨h, rfl⟩)
    · simp only [LieDerivation.lie_apply, map_add, qTensorActDeriv_tm, had, tm_sub_left,
        eq_sub_of_add_eq (leibniz_lie g₁ g₂ g).symm, tm_sub_right]; abel
    · simp only [LieDerivation.lie_apply, qTensorActDeriv_qBrace, had, qBrace_sub]

@[simp, grind =] theorem qTensorAct_tm {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (g' : L) (h : H) (g : L) :
    qTensorAct R q L H g' (tm q h g) =
      tm q ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g + tm q h ⁅g', g⁆ := qTensorActDeriv_tm g' h g
@[simp, grind =] theorem qTensorAct_qBrace {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL}
    [LieRing L] [LieAlgebra R L] {H : LieIdeal R L} (g' : L) (h : H) :
    qTensorAct R q L H g' (qBrace q h) = qBrace q ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ :=
  qTensorActDeriv_qBrace g' h

/-- The `q`-crossed `L`-module `ξ^⊗ : QTensor R q L H → L` (`Proposition 2.6`). -/
noncomputable def qTensorCrossedModule (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    CrossedModule R (QTensor R q L H) L where
  bdry := xiTensor R q L H
  act := qTensorAct R q L H
  bdry_act g' x := by
    induction x using QTensor.induction_on with
    | tm_mem h _ => simp only [qTensorAct_tm, map_add, xiTensor_tm]; rw [leibniz_lie,
        ← lie_skew (h : L) g', neg_lie]; abel
    | qBrace_mem _ => simp [← Nat.cast_smul_eq_nsmul R, lie_smul]
    | zero_mem => simp
    | add_mem _ _ a b => simp only [map_add, a, b, lie_add]
    | smul_mem _ _ a => simp only [map_smul, a, lie_smul]
  act_bdry x y := by
    revert y
    suffices h : (qTensorAct R q L H).comp (xiTensor R q L H) =
        LieDerivation.ad R (QTensor R q L H) from
      fun y ↦ (LieDerivation.congr_fun (DFunLike.congr_fun h x) y).trans (ad_apply_eq x y)
    refine QTensor.hom_ext (fun h₁ g₁ ↦ ?_) (fun _ h₁ ↦ ?_) <;>
      apply LieDerivation.ext_of_lieSpan_eq_top _ QTensor.lieSpan_eq_top <;>
      rintro _ (⟨h₂, g₂, rfl⟩ | ⟨h₂, rfl⟩)
    · simp only [LieHom.comp_apply, xiTensor_tm, qTensorAct_tm, ad_apply_eq, t6]
      let k : H := ⟨⁅(h₁ : L), g₁⁆, lie_mem_left R L H _ _ h₁.2⟩
      rw [show (⟨⁅(k : L), (h₂ : L)⁆, H.lie_mem h₂.2⟩ : H) = ⁅k, h₂⁆ from
        Subtype.ext (coe_bracket_ideal k h₂).symm, sub_eq_iff_eq_add.mp (t4 k h₂ g₂).symm]
    · simp only [LieHom.comp_apply, xiTensor_tm, qTensorAct_qBrace, ad_apply_eq]
      rw [← lie_skew (tm q h₁ g₁) (qBrace q h₂), bracket_qBrace_eq_qBrace_lie, xiTensor_tm,
        ← qBrace_neg]
      exact congrArg (qBrace q) (Subtype.ext (by dsimp; exact (lie_skew _ _).symm))
    · simp only [LieHom.comp_apply, xiTensor_qBrace, qTensorAct_tm, ad_apply_eq]; rw [t7]; rfl
    · simp only [LieHom.comp_apply, xiTensor_qBrace, qTensorAct_qBrace, ad_apply_eq, t9]
      rw [show (⟨⁅q • (h₁ : L), (h₂ : L)⁆, H.lie_mem h₂.2⟩ : H) =
        ⟨⁅(h₁ : L), q • (h₂ : L)⁆, lie_mem_left R L H _ _ h₁.2⟩ from
          Subtype.ext (by simp only [← Nat.cast_smul_eq_nsmul R, smul_lie, lie_smul]),
        t10, ← tm_nsmul_left]

section Prop26ExtHelpers

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L] {H : LieIdeal R L}

private noncomputable def qExteriorActDeriv (g' : L) :
    LieDerivation R (QExterior R q L H) (QExterior R q L H) :=
  let π := qExteriorMk R q L H
  let Φ₀ : QTensor R q L H →ₗ⁅R⁆ TangentLie (QExterior R q L H) :=
    { toFun := fun x ↦ TangentLie.mk (π (qTensorAct R q L H g' x)) (π x)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      map_lie' := fun {_ _} ↦ TangentLie.ext (by
        rw [LieDerivation.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie, add_comm]
        rfl) (LieHom.map_lie _ _ _) }
  let Φ := qExteriorLiftOfQTensor Φ₀ fun h ↦ TangentLie.ext (by
    change π (qTensorAct R q L H g' (tm q h (h : L))) = 0
    rw [qTensorAct_tm, map_add, qExteriorMk_tm, qExteriorMk_tm,
      wedge_skew ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ h, neg_add_cancel]) (wedge_self_eq_zero h)
  TangentLie.toLieDerivation Φ <| QExterior.hom_ext
    (fun _ _ ↦ by
      change (Φ (qExteriorMk R q L H (tm q _ _))).snd = _
      dsimp [Φ, Φ₀]; rw [qExteriorLiftOfQTensor_qExteriorMk]; rfl)
    (fun _ _ ↦ by
      change (Φ (qExteriorMk R q L H (qBrace q _))).snd = _
      dsimp [Φ, Φ₀]; rw [qExteriorLiftOfQTensor_qExteriorMk]; rfl)

private lemma qExteriorActDeriv_qExteriorMk (g' : L) (x : QTensor R q L H) :
    qExteriorActDeriv (R := R) (q := q) g' (qExteriorMk R q L H x) =
      qExteriorMk R q L H (qTensorAct R q L H g' x) := by
  dsimp [qExteriorActDeriv, TangentLie.toLieDerivation]
  rw [qExteriorLiftOfQTensor_qExteriorMk]; rfl

end Prop26ExtHelpers

/-- Lie action of `L` on `QExterior R q L H` by derivations (`Proposition 2.6`). -/
noncomputable def qExteriorAct (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    L →ₗ⁅R⁆ LieDerivation R (QExterior R q L H) (QExterior R q L H) where
  toFun g' := qExteriorActDeriv g'
  map_add' _ _ := LieDerivation.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y; simp [qExteriorActDeriv_qExteriorMk]
  map_smul' _ _ := LieDerivation.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y; simp [qExteriorActDeriv_qExteriorMk]
  map_lie' {_ _} := LieDerivation.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y
    simp only [LieDerivation.lie_apply, qExteriorActDeriv_qExteriorMk, LieHom.map_lie, map_sub]

/-- The `q`-crossed `L`-module `ξ^∧ : QExterior R q L H → L` (`Proposition 2.6`). -/
noncomputable def qExteriorCrossedModule (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] (H : LieIdeal R L) :
    CrossedModule R (QExterior R q L H) L where
  bdry := xiExterior R q L H
  act := qExteriorAct R q L H
  bdry_act g' y := by
    obtain ⟨x, rfl⟩ := qExteriorMk_surjective R q L H y
    simp only [qExteriorActDeriv_qExteriorMk, qExteriorAct, LieHom.coe_mk, xiExterior_qExteriorMk]
    exact (qTensorCrossedModule R q L H).bdry_act g' x
  act_bdry y₁ y₂ := by
    obtain ⟨x₁, rfl⟩ := qExteriorMk_surjective R q L H y₁
    obtain ⟨x₂, rfl⟩ := qExteriorMk_surjective R q L H y₂
    simp only [xiExterior_qExteriorMk, qExteriorAct, LieHom.coe_mk,
      qExteriorActDeriv_qExteriorMk, ← LieHom.map_lie]
    exact congrArg (qExteriorMk R q L H) ((qTensorCrossedModule R q L H).act_bdry x₁ x₂)

section Prop26API

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L] {H : LieIdeal R L}

@[simp, grind =] theorem qExteriorAct_qExteriorMk (g' : L) (x : QTensor R q L H) :
    qExteriorAct R q L H g' (qExteriorMk R q L H x) =
      qExteriorMk R q L H (qTensorAct R q L H g' x) := qExteriorActDeriv_qExteriorMk g' x
@[simp, grind =] theorem qExteriorAct_wedge (g' : L) (h : H) (g : L) :
    qExteriorAct R q L H g' (wedge q h g) =
      wedge q ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ g + wedge q h ⁅g', g⁆ := by
  rw [wedge, qExteriorAct_qExteriorMk, qTensorAct_tm, map_add, qExteriorMk_tm, qExteriorMk_tm]
@[simp, grind =] theorem qExteriorAct_qBraceExt (g' : L) (h : H) :
    qExteriorAct R q L H g' (qBraceExt q h) = qBraceExt q ⟨⁅g', (h : L)⁆, H.lie_mem h.2⟩ := by
  rw [qBraceExt, qExteriorAct_qExteriorMk, qTensorAct_qBrace, qExteriorMk_qBrace]

theorem qTensorCrossedModule_bdry_def :
    (qTensorCrossedModule R q L H).bdry = xiTensor R q L H := by rfl
theorem qTensorCrossedModule_act_def :
    (qTensorCrossedModule R q L H).act = qTensorAct R q L H := by rfl
theorem isQCrossed_qTensorCrossedModule : IsQCrossed q (qTensorCrossedModule R q L H) := by
  rw [isQCrossed_iff]; intro k hk
  rw [(qTensorCrossedModule R q L H).mem_kerIdeal, qTensorCrossedModule_bdry_def] at hk
  rw [← qBrace_xiTensor k, show (⟨xiTensor R q L H k, xiTensor_mem_ideal k⟩ : H) = 0 from
    Subtype.ext hk, qBrace_zero]
theorem qExteriorCrossedModule_bdry_def :
    (qExteriorCrossedModule R q L H).bdry = xiExterior R q L H := by rfl
theorem qExteriorCrossedModule_act_def :
    (qExteriorCrossedModule R q L H).act = qExteriorAct R q L H := by rfl
theorem isQCrossed_qExteriorCrossedModule : IsQCrossed q (qExteriorCrossedModule R q L H) := by
  rw [isQCrossed_iff]; intro k hk
  rw [(qExteriorCrossedModule R q L H).mem_kerIdeal, qExteriorCrossedModule_bdry_def] at hk
  rw [← qBrace_xiExterior k, show (⟨xiExterior R q L H k, xiExterior_mem_ideal k⟩ : H) = 0 from
    Subtype.ext hk, qBraceExt_zero]

end Prop26API

/-! ### 6. $q$-perfect Lie algebras and the universal $q$-central extension (`Remark`) -/

/-- A Lie algebra `L` is `q`-perfect if `L = L #_q L`. -/
def IsQPerfect (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] : Prop := qHash R q L ⊤ = ⊤

@[simp, grind =] theorem isQPerfect_iff (R : Type uR) [CommRing R] (q : ℕ) (L : Type uL)
    [LieRing L] [LieAlgebra R L] : IsQPerfect R q L ↔ qHash R q L ⊤ = ⊤ := by rfl
theorem isQPerfect_zero_iff (R : Type uR) [CommRing R] (L : Type uL)
    [LieRing L] [LieAlgebra R L] : IsQPerfect R 0 L ↔ derivedSeries R L 1 = ⊤ := by
  rw [isQPerfect_iff, qHash_zero_top]

section QPerfectAPI

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L]

theorem IsQPerfect.surjective_xiTensor (hL : IsQPerfect R q L) :
    Function.Surjective (xiTensor R q L ⊤) :=
  (xiTensor_surjective_iff_qHash_eq_top (H := ⊤)).mpr hL
theorem IsQPerfect.surjective_xiExterior (hL : IsQPerfect R q L) :
    Function.Surjective (xiExterior R q L ⊤) :=
  (xiExterior_surjective_iff_qHash_eq_top (H := ⊤)).mpr hL

private lemma tm_xiH_induction {H : LieIdeal R L} {y : QTensor R q L H}
    (htm : ∀ (h₁ : H) (g₁ : L), tm q ⟨⁅(h₁ : L), g₁⁆, lie_mem_left R L H _ _ h₁.2⟩
      (xiTensor R q L H y) = ⁅tm q h₁ g₁, y⁆)
    (hqb : ∀ h₁ : H, tm q (q • h₁) (xiTensor R q L H y) = ⁅qBrace q h₁, y⁆)
    (x : QTensor R q L H) : tm q (xiH x) (xiTensor R q L H y) = ⁅x, y⁆ := by
  induction x using QTensor.induction_on with
  | tm_mem h₁ g₁ => rw [xiH_tm]; exact htm h₁ g₁
  | qBrace_mem h₁ => rw [xiH_qBrace]; exact hqb h₁
  | zero_mem => rw [map_zero, tm_zero_left, zero_lie]
  | add_mem _ _ a b => rw [map_add, t2, add_lie, a, b]
  | smul_mem _ _ a => rw [map_smul, ← t1a, smul_lie, a]

/-- Fundamental bilinear identity: `ξ^⊗(x) ⊗ ξ^⊗(y) = [x, y]` for all
`x, y : QTensor R q L H`. -/
theorem tm_xiTensor {H : LieIdeal R L} (x y : QTensor R q L H) :
    tm q ⟨xiTensor R q L H x, xiTensor_mem_ideal x⟩ (xiTensor R q L H y) = ⁅x, y⁆ := by
  change tm q (xiH x) (xiTensor R q L H y) = ⁅x, y⁆
  induction y using QTensor.induction_on generalizing x with
  | tm_mem h₂ g₂ =>
    refine tm_xiH_induction (fun h₁ g₁ ↦ by simp [t6]) (fun h₁ ↦ ?_) x
    have h4 := t4 (q := q) (q • h₁) h₂ g₂; rw [coe_nsmul_ideal] at h4
    rw [xiTensor_tm, t7]; exact sub_eq_iff_eq_add.mp h4.symm
  | qBrace_mem h₂ =>
    refine tm_xiH_induction (fun h₁ g₁ ↦ ?_) (fun h₁ ↦ by rw [xiTensor_qBrace, t9]) x
    rw [xiTensor_qBrace, tm_nsmul_right, ← t10, ← lie_skew (tm q h₁ g₁) (qBrace q h₂),
      bracket_qBrace_eq_qBrace_lie, ← qBrace_neg]
    exact congrArg (qBrace q) (Subtype.ext (by dsimp; rw [xiTensor_tm, ← lie_skew]))
  | zero_mem => simp
  | add_mem _ _ a b => rw [map_add, t3, lie_add, a x, b x]
  | smul_mem _ _ a => rw [map_smul, ← t1b, lie_smul, a x]

/-- When `L` is `q`-perfect, the quotient map `L ⊗^q L → L ∧^q L` is bijective (`Remark`). -/
theorem qExteriorMk_bijective_of_isQPerfect (hL : IsQPerfect R q L) :
    Function.Bijective (qExteriorMk R q L ⊤) := by
  refine ⟨?_, qExteriorMk_surjective R q L ⊤⟩
  rw [← LieHom.ker_eq_bot, qExteriorMk_ker, qExteriorRelIdeal, LieSubmodule.lieSpan_eq_bot_iff]
  rintro _ ⟨h, rfl⟩
  obtain ⟨z, hz⟩ := hL.surjective_xiTensor (h : L)
  rw [show h = xiH z from Subtype.ext hz.symm]; exact (tm_xiTensor z z).trans (lie_self z)

/-- Canonical Lie algebra isomorphism `L ⊗^q L ≃ₗ⁅R⁆ L ∧^q L` for a `q`-perfect Lie algebra
`L` (`Remark`). -/
noncomputable def qTensorEquivQExteriorOfIsQPerfect (hL : IsQPerfect R q L) :
    QTensor R q L ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤ :=
  LieEquiv.ofBijective (qExteriorMk R q L ⊤) (qExteriorMk_bijective_of_isQPerfect hL)

@[simp, grind =] theorem qTensorEquivQExteriorOfIsQPerfect_toLieHom (hL : IsQPerfect R q L) :
    (qTensorEquivQExteriorOfIsQPerfect hL : QTensor R q L ⊤ →ₗ⁅R⁆ QExterior R q L ⊤) =
      qExteriorMk R q L ⊤ := LieHom.ext fun _ ↦ rfl
@[simp, grind =] theorem qTensorEquivQExteriorOfIsQPerfect_apply (hL : IsQPerfect R q L)
    (x : QTensor R q L ⊤) :
    qTensorEquivQExteriorOfIsQPerfect hL x = qExteriorMk R q L ⊤ x := by rfl

/-- For a `q`-perfect Lie algebra `L`, `ξ^⊗ : L ⊗^q L →ₗ⁅R⁆ L` is a `q`-central extension
(`Remark`). -/
theorem isQCentralExtension_xiTensor_of_isQPerfect (hL : IsQPerfect R q L) :
    IsQCentralExtension q (xiTensor R q L ⊤) :=
  (isQCrossed_qTensorCrossedModule (R := R) (q := q) (L := L) (H := ⊤)).isQCentralExtension_bdry
    hL.surjective_xiTensor

/-- Universal property of `ξ^⊗ : L ⊗^q L →ₗ⁅R⁆ L` among all `q`-central extensions of a
`q`-perfect Lie algebra `L` (`Remark`). -/
theorem existsUnique_hom_xiTensor_of_isQPerfect (hL : IsQPerfect R q L)
    {E : Type uE} [LieRing E] [LieAlgebra R E] {π : E →ₗ⁅R⁆ L}
    (hπ : IsQCentralExtension q π) :
    ∃! φ : QTensor R q L ⊤ →ₗ⁅R⁆ E, π.comp φ = xiTensor R q L ⊤ := by
  let s : L → E := fun x ↦ (hπ.surjective x).choose
  have hs (x : L) : π (s x) = x := (hπ.surjective x).choose_spec
  have hlie {a₁ a₂ b₁ b₂ : E} (ha : π a₁ = π a₂) (hb : π b₁ = π b₂) : ⁅a₁, b₁⁆ = ⁅a₂, b₂⁆ := by
    rw [hπ.lie_eq_of_apply_eq ha _, ← lie_skew _ _, hπ.lie_eq_of_apply_eq hb _, lie_skew]
  let φ : QTensor R q L ⊤ →ₗ⁅R⁆ E :=
    qTensorLift (fun h g ↦ ⁅s (h : L), s g⁆) (fun h ↦ q • s (h : L))
      (fun _ _ _ ↦ by rw [← smul_lie]; exact hlie (by simp [hs]) rfl)
      (fun _ _ _ ↦ by rw [← lie_smul]; exact hlie rfl (by simp [hs]))
      (fun _ _ _ ↦ by rw [← add_lie]; exact hlie (by simp [hs]) rfl)
      (fun _ _ _ ↦ by rw [← lie_add]; exact hlie rfl (by simp [hs]))
      (fun h₁ h₂ g ↦ by
        rw [hlie (a₂ := ⁅s (h₁ : L), s (h₂ : L)⁆) (by simp [hs]) rfl,
          eq_sub_of_add_eq (leibniz_lie (s (h₁ : L)) (s (h₂ : L)) (s g)).symm]
        congr 1 <;> exact hlie rfl (by simp [hs]))
      (fun h g₁ g₂ ↦ by
        have hid : ⁅s (h : L), ⁅s g₁, s g₂⁆⁆ =
            ⁅⁅s g₂, s (h : L)⁆, s g₁⁆ - ⁅⁅s g₁, s (h : L)⁆, s g₂⁆ := by
          rw [leibniz_lie, ← lie_skew (s g₁) ⁅s (h : L), s g₂⁆, ← lie_skew (s g₁) (s (h : L)),
            ← lie_skew (s g₂) (s (h : L)), neg_lie, neg_lie]; abel
        rw [hlie (b₂ := ⁅s g₁, s g₂⁆) rfl (by simp [hs]), hid]
        congr 1 <;> exact hlie (by simp [hs]) rfl)
      (fun _ _ _ _ ↦ hlie (by simp [hs]) (by simp [hs]))
      (fun _ _ _ _ ↦ by
        rw [leibniz_lie]
        exact congrArg₂ HAdd.hAdd (hlie (by simp [hs]) rfl) (hlie rfl (by simp [hs])))
      (fun _ r r' h₁ h₂ ↦ by
        rw [hπ.q_smul_eq_of_apply_eq (e₂ := r • s (h₁ : L) + r' • s (h₂ : L)) (by simp [hs])]
        simp only [smul_add, ← Nat.cast_smul_eq_nsmul R, smul_comm (q : R)])
      (fun _ _ _ ↦ hlie (by simp [hs]) (by simp [hs]))
      (fun _ _ _ ↦ hπ.q_smul_eq_of_apply_eq (by simp [hs]))
  have hcomp : π.comp φ = xiTensor R q L ⊤ := QTensor.hom_ext (fun _ _ ↦ by simp [φ, hs])
    (fun hq h ↦ by simp [φ, qTensorLift_qBrace_of_pos (hq := hq), hs])
  have hπeq (ψ : QTensor R q L ⊤ →ₗ⁅R⁆ E) (hψ : π.comp ψ = xiTensor R q L ⊤) (z) :
      π (ψ z) = π (φ z) := (DFunLike.congr_fun hψ z).trans (DFunLike.congr_fun hcomp z).symm
  refine ⟨φ, hcomp, fun ψ hψ ↦ QTensor.hom_ext (fun h g ↦ ?_) (fun _ h ↦ ?_)⟩
  · obtain ⟨z₁, hz₁⟩ := hL.surjective_xiTensor (h : L)
    obtain ⟨z₂, hz₂⟩ := hL.surjective_xiTensor g
    rw [show h = ⟨xiTensor R q L ⊤ z₁, trivial⟩ from Subtype.ext hz₁.symm, ← hz₂,
      tm_xiTensor, LieHom.map_lie, LieHom.map_lie]
    exact hlie (hπeq ψ hψ z₁) (hπeq ψ hψ z₂)
  · obtain ⟨z, hz⟩ := hL.surjective_xiTensor (h : L)
    rw [show h = ⟨xiTensor R q L ⊤ z, trivial⟩ from Subtype.ext hz.symm, qBrace_xiTensor,
      map_nsmul, map_nsmul]
    exact hπ.q_smul_eq_of_apply_eq (hπeq ψ hψ z)

end QPerfectAPI

end Papers.arxiv_2306_01380
