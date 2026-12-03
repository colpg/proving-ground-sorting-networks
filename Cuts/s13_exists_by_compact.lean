import Sorting.Statements
theorem Sorting.s13_exists_by_compact (s : Sorting.s13_compact_start.Statement)
    (r : Sorting.s13_compact_ranges.Statement) : Sorting.s13_closure_exists.Statement :=
  ⟨ColonyS13Keys.S,99736,by decide,r,s⟩
