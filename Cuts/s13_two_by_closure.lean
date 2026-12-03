import Sorting.Statements
theorem Sorting.s13_two_by_closure (h : Sorting.s13_closure_sound.Statement)
    (t : Sorting.s13_closure_exists.Statement) : Sorting.s13_two_value.Statement := by
  obtain ⟨S,N,n,r,s⟩ := t
  exact h S N n r s
