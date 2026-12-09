import Mathlib

open scoped BigOperators

/-- The defining relations of the ordinary Temperley–Lieb algebra. -/
def FloresPeltolaValenced.tlRel (n : ℕ) (ν : ℂ)
    (x y : FreeAlgebra ℂ (Fin (n - 1))) : Prop :=
  (∃ i : Fin (n - 1),
    x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ i ∧ y = ν • FreeAlgebra.ι ℂ i) ∨
  (∃ i j : Fin (n - 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i ∧
    y = FreeAlgebra.ι ℂ i) ∨
  (∃ i j : Fin (n - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
    x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j ∧
    y = FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

abbrev FloresPeltolaValenced.TL (n : ℕ) (ν : ℂ) :=
  RingQuot (FloresPeltolaValenced.tlRel n ν)

noncomputable def FloresPeltolaValenced.tlGen (n : ℕ) (ν : ℂ) (i : ℕ) :
    FloresPeltolaValenced.TL n ν :=
  if h : 1 ≤ i ∧ i < n then
    RingQuot.mkAlgHom ℂ (FloresPeltolaValenced.tlRel n ν)
      (FreeAlgebra.ι ℂ ⟨i - 1, by omega⟩)
  else 0

/-- The Laurent polynomial for the quantum integer. -/
noncomputable def FloresPeltolaValenced.qint (q : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, q ^ ((k : ℤ) - 1 - 2 * (j : ℤ))

noncomputable def FloresPeltolaValenced.pbar (q : ℂ) : ℕ∞ :=
  if q = 1 ∨ q = -1 then ⊤ else
    if orderOf (q ^ 2) = 0 then ⊤ else (orderOf (q ^ 2) : ℕ∞)

/-- Two entries of size one separate successive specified sizes. -/
def FloresPeltolaValenced.sizes (m : ℕ) (k : Fin (m + 1) → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (3 * m + 1) =>
    if i.val % 3 = 0 then k ⟨i.val / 3, by omega⟩ else 1

noncomputable def FloresPeltolaValenced.projector (q : ℂ) (n offset size : ℕ) :
    FloresPeltolaValenced.TL n (-q - q⁻¹) :=
  Nat.rec 1 (fun k p => p +
    (FloresPeltolaValenced.qint q k / FloresPeltolaValenced.qint q (k + 1)) •
    (p * FloresPeltolaValenced.tlGen n (-q - q⁻¹) (offset + k) * p)) size

noncomputable def FloresPeltolaValenced.composite (q : ℂ) (σ : List ℕ) :
    FloresPeltolaValenced.TL σ.sum (-q - q⁻¹) :=
  ((List.range σ.length).map fun i =>
    FloresPeltolaValenced.projector q σ.sum (σ.take i).sum (σ[i]?.getD 0)).prod

/-- The four relation families for the abstract valenced presentation. -/
noncomputable def FloresPeltolaValenced.valencedRel (q : ℂ) (σ : List ℕ)
    (x y : FreeAlgebra ℂ (Fin (σ.length - 1))) : Prop :=
  let u : Fin (σ.length - 1) → FreeAlgebra ℂ (Fin (σ.length - 1)) := FreeAlgebra.ι ℂ
  let s := fun i : ℕ => σ[i]?.getD 0
  let quantumInteger := FloresPeltolaValenced.qint q
  (∃ i j : Fin (σ.length - 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    s i.val = 1 ∧ s (i.val + 1) = 1 ∧
    x = u i * u j * u i ∧ y = u i) ∨
  (∃ i j : Fin (σ.length - 1), i.val + 1 = j.val ∧
    s i.val = 1 ∧ s (j.val + 1) = 1 ∧
    x = u i * u j * u i - u j * u i * u j ∧
    y = (1 / (quantumInteger (s j.val)) ^ 2) • (u i - u j)) ∨
  (∃ i : Fin (σ.length - 1),
    let r := max (s i.val) (s (i.val + 1))
    x = u i * u i ∧ y = (-(quantumInteger (r + 1) / quantumInteger r)) • u i) ∨
  (∃ i j : Fin (σ.length - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
    x = u i * u j ∧ y = u j * u i)

abbrev FloresPeltolaValenced.Presentation (q : ℂ) (σ : List ℕ) :=
  RingQuot (FloresPeltolaValenced.valencedRel q σ)

/-- The existence of a unital complex algebra isomorphism onto the projector corner. -/
def wishpool_target_prop : Prop :=
  ∀ q : ℂ, q ≠ 0 → ∀ (m : ℕ) (k : Fin (m + 1) → ℕ),
    (∀ i, 0 < k i ∧ (k i : ℕ∞) < FloresPeltolaValenced.pbar q) →
    let σ := FloresPeltolaValenced.sizes m k
    let p := FloresPeltolaValenced.composite q σ
    ∃ f : FloresPeltolaValenced.Presentation q σ →ₗ[ℂ]
        FloresPeltolaValenced.TL σ.sum (-q - q⁻¹),
      f 1 = p ∧
      Function.Injective f ∧
      (∀ a b, f (a * b) = f a * f b) ∧
      (∀ z, (∃ a, f a = z) ↔ ∃ t, p * t * p = z)
