import Algebra

namespace Rps

def winner (a b : Fin 3) : Fin 3 :=
  if a = b then a else if a + 1 = b then a else b

def standardVector {F : Type} [Field F] (i : Fin 3) : Vec F := Pi.single i 1

theorem mul_standardVector {F : Type} [Field F] (a b : Fin 3) :
    mul (standardVector (F := F) a) (standardVector b) = standardVector (winner a b) := by
  ext i
  fin_cases a <;> fin_cases b <;> fin_cases i <;> norm_num [mul, winner, standardVector, Pi.single_apply]

def Term.outputIndex {n : ℕ} (m : Fin n → Fin 3) : Term n → Fin 3
  | .leaf i => m i
  | .fork left right => winner (left.outputIndex m) (right.outputIndex m)

theorem Term.evaluate_standardVector {F : Type} [Field F] {n : ℕ}
    (t : Term n) (m : Fin n → Fin 3) :
    t.evaluate (fun i => standardVector (F := F) (m i)) =
      standardVector (t.outputIndex m) := by
  induction t with
  | leaf i => rfl
  | fork l r hl hr =>
    simp only [Term.evaluate, Term.outputIndex, hl, hr, mul_standardVector]

structure Entry (n : ℕ) where
  a : ℤ
  b : ℤ
  term : Term n

def Entry.coefficient {F : Type} [Field F] {n : ℕ} (w : F) (e : Entry n) : F :=
  (e.a : F) + (e.b : F) * w

def Entry.scaledBy {n : ℕ} (sgn : ℤ) (e : Entry n) : Entry n :=
  ⟨sgn * e.a, sgn * e.b, e.term⟩

def Term.rename {n : ℕ} (f : Fin n → Fin n) : Term n → Term n
  | .leaf i => .leaf (f i)
  | .fork l r => .fork (l.rename f) (r.rename f)

def altOnFirstThree {n : ℕ} (hn : 3 ≤ n) (es : List (Entry n)) : List (Entry n) :=
  let alt (a b c : Fin 3) (s : ℤ) : List (Entry n) := es.map fun e =>
    let f (i : Fin n) := if hi : i.val < 3 then
      ((![a, b, c] : Fin 3 → Fin 3) ⟨i.val, hi⟩).castLE hn
    else i
    { e.scaledBy s with term := e.term.rename f }
  alt 0 1 2 1 ++ alt 0 2 1 (-1) ++ alt 1 0 2 (-1) ++
    alt 1 2 0 1 ++ alt 2 0 1 1 ++ alt 2 1 0 (-1)

def evenSafe : List (Entry 5) :=
  let x := Term.leaf
  let m := Term.fork
  altOnFirstThree (by decide)
    [⟨2, 0, m (x 0) (m (m (x 1) (m (x 2) (x 4))) (x 3))⟩,
     ⟨1, 2, m (x 0) (m (x 1) (m (x 2) (m (x 3) (x 4))))⟩,
     ⟨-3, -2, m (x 0) (m (x 1) (m (m (x 2) (x 4)) (x 3)) )⟩,
     ⟨1, 0, m (x 0) (m (m (x 1) (x 4)) (m (x 2) (x 3)))⟩]

def charTwo : List (Entry 6) :=
  let x := Term.leaf
  let m := Term.fork
  altOnFirstThree (by decide)
    [⟨1, 0, m (x 0) (m (x 1) (m (m (m (x 2) (x 5)) (x 4)) (x 3)))⟩,
     ⟨1, 1, m (x 0) (m (x 1) (m (x 2) (m (x 3) (m (x 4) (x 5)))))⟩,
     ⟨0, 1, m (x 0) (m (x 1) (m (x 2) (m (m (x 3) (x 5)) (x 4))))⟩,
     ⟨1, 0, m (x 0) (m (x 1) (m (x 2) (m (m (x 3) (x 4)) (x 5))))⟩,
     ⟨1, 0, m (x 0) (m (x 1) (m (m (x 2) (m (x 4) (x 5))) (x 3)))⟩,
     ⟨1, 0, m (x 0) (m (x 1) (m (m (x 2) (x 5)) (m (x 3) (x 4))))⟩,
     ⟨1, 0, m (x 0) (m (x 1) (m (m (x 2) (x 4)) (m (x 3) (x 5))))⟩]

def Full {n : ℕ} (es : List (Entry n)) : Prop :=
  ∀ j : Fin es.length, es[j].term.Full

instance {n : ℕ} (es : List (Entry n)) : Decidable (Full es) :=
  inferInstanceAs (Decidable (∀ j : Fin es.length, es[j].term.Full))

theorem evenSafe_full : Full evenSafe := by decide
theorem charTwo_full : Full charTwo := by decide

noncomputable def poly {F : Type} [Field F] {n : ℕ} (es : List (Entry n)) (h : Full es)
    (w : F) : MultilinearMap F (fun _ : Fin n => Vec F) (Vec F) :=
  ∑ j : Fin es.length, (es[j].coefficient w) • es[j].term.asMultilinearMap (h j)

theorem poly_apply {F : Type} [Field F] {n : ℕ} (es : List (Entry n)) (h : Full es)
    (w : F) (m : Fin n → Vec F) (i : Fin 3) :
    poly es h w m i = ∑ j : Fin es.length, es[j].coefficient w * es[j].term.evaluate m i := by
  simp [poly, Term.asMultilinearMap, Finset.sum_apply, smul_eq_mul]

def basisCoeff {n : ℕ} (es : List (Entry n)) (m : Fin n → Fin 3) (i : Fin 3) : ℤ × ℤ :=
  ((es.map (fun e => if e.term.outputIndex m = i then e.a else 0)).sum,
   (es.map (fun e => if e.term.outputIndex m = i then e.b else 0)).sum)

def interpret {F : Type} [Field F] (w : F) (c : ℤ × ℤ) : F := (c.1 : F) + (c.2 : F) * w

theorem poly_on_basis {F : Type} [Field F] {n : ℕ} (es : List (Entry n)) (h : Full es)
    (w : F) (m : Fin n → Fin 3) (i : Fin 3) :
    poly es h w (fun j => standardVector (F := F) (m j)) i =
      interpret w (basisCoeff es m i) := by
  rw [poly_apply]
  simp only [basisCoeff, interpret]
  have sumCast (component : Entry n → ℤ) (es : List (Entry n)) :
      ((es.map (fun e => if e.term.outputIndex m = i then component e else 0)).sum : F) =
        ∑ j : Fin es.length,
          ((if es[j].term.outputIndex m = i then component es[j] else 0 : ℤ) : F) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := es), List.map_ofFn, List.sum_ofFn]
    simp only [Int.cast_sum]
    rfl
  rw [sumCast Entry.a, sumCast Entry.b, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change es[j].coefficient w * es[j].term.evaluate (fun j => standardVector (F := F) (m j)) i =
    ((if es[j].term.outputIndex m = i then es[j].a else 0 : ℤ) : F) +
      ((if es[j].term.outputIndex m = i then es[j].b else 0 : ℤ) : F) * w
  rw [Term.evaluate_standardVector]
  by_cases hj : es[j].term.outputIndex m = i <;>
    simp only [standardVector, Pi.single_apply, eq_comm (a := i), hj, ite_true, ite_false, Int.cast_zero,
      zero_mul, mul_zero, mul_one, add_zero, Entry.coefficient]

end Rps
