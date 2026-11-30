import Proofs.Stable9Rows0
import Proofs.Stable9Rows12
import Proofs.Stable9Rows24
import Proofs.Stable9Rows36
import Proofs.Stable9Rows48
import Proofs.Stable9Rows60
import Proofs.Stable9Rows72
import Proofs.Stable9Rows84
import Proofs.Stable9Rows96
namespace SortingCapacityPilot.Stable9
open Sections Checked
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table (i : Nat) : Row :=
  let page := i / 128
  if i < 12359 then
    ((if page < 48 then (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then rows0 else (if page < 2 then rows1 else rows2)) else (if page < 4 then rows3 else (if page < 5 then rows4 else rows5))) else (if page < 9 then (if page < 7 then rows6 else (if page < 8 then rows7 else rows8)) else (if page < 10 then rows9 else (if page < 11 then rows10 else rows11)))) else (if page < 18 then (if page < 15 then (if page < 13 then rows12 else (if page < 14 then rows13 else rows14)) else (if page < 16 then rows15 else (if page < 17 then rows16 else rows17))) else (if page < 21 then (if page < 19 then rows18 else (if page < 20 then rows19 else rows20)) else (if page < 22 then rows21 else (if page < 23 then rows22 else rows23))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then rows24 else (if page < 26 then rows25 else rows26)) else (if page < 28 then rows27 else (if page < 29 then rows28 else rows29))) else (if page < 33 then (if page < 31 then rows30 else (if page < 32 then rows31 else rows32)) else (if page < 34 then rows33 else (if page < 35 then rows34 else rows35)))) else (if page < 42 then (if page < 39 then (if page < 37 then rows36 else (if page < 38 then rows37 else rows38)) else (if page < 40 then rows39 else (if page < 41 then rows40 else rows41))) else (if page < 45 then (if page < 43 then rows42 else (if page < 44 then rows43 else rows44)) else (if page < 46 then rows45 else (if page < 47 then rows46 else rows47)))))) else (if page < 72 then (if page < 60 then (if page < 54 then (if page < 51 then (if page < 49 then rows48 else (if page < 50 then rows49 else rows50)) else (if page < 52 then rows51 else (if page < 53 then rows52 else rows53))) else (if page < 57 then (if page < 55 then rows54 else (if page < 56 then rows55 else rows56)) else (if page < 58 then rows57 else (if page < 59 then rows58 else rows59)))) else (if page < 66 then (if page < 63 then (if page < 61 then rows60 else (if page < 62 then rows61 else rows62)) else (if page < 64 then rows63 else (if page < 65 then rows64 else rows65))) else (if page < 69 then (if page < 67 then rows66 else (if page < 68 then rows67 else rows68)) else (if page < 70 then rows69 else (if page < 71 then rows70 else rows71))))) else (if page < 84 then (if page < 78 then (if page < 75 then (if page < 73 then rows72 else (if page < 74 then rows73 else rows74)) else (if page < 76 then rows75 else (if page < 77 then rows76 else rows77))) else (if page < 81 then (if page < 79 then rows78 else (if page < 80 then rows79 else rows80)) else (if page < 82 then rows81 else (if page < 83 then rows82 else rows83)))) else (if page < 90 then (if page < 87 then (if page < 85 then rows84 else (if page < 86 then rows85 else rows86)) else (if page < 88 then rows87 else (if page < 89 then rows88 else rows89))) else (if page < 93 then (if page < 91 then rows90 else (if page < 92 then rows91 else rows92)) else (if page < 95 then (if page < 94 then rows93 else rows94) else (if page < 96 then rows95 else rows96))))))))[i%128]?.getD ⟨0,0,0⟩
  else ⟨0,0,0⟩
end SortingCapacityPilot.Stable9
