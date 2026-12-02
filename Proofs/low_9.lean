import Cuts.low_9_by_trace
import Proofs.low9_trace_sound
import Proofs.low9_trace_exists
-- The closing proof of cut low_9_by_trace: written from names, and judged like any other answer.

theorem Sorting.low_9 : Sorting.low_9.Statement := Sorting.low_9_by_trace Sorting.low9_trace_sound Sorting.low9_trace_exists
