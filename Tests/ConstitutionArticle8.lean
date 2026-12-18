import CnLaw.Semantics.Constitution.GeneralPrinciples.CollectiveEconomy
import CnLaw.Syntax.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Generated.Constitution.RetainedParagraphs

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article8.reviewProjection.sentences
private def textOfRight := boundedRuralRights.model.reading.source.quotation
private def paragraphOne (edition : String) := rows.filter fun row =>
  row.source.provision.edition == edition && row.source.provision.paragraph == "1"

#guard rows.length == 27
#guard editions.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    [1, 2, 3].all fun p =>
      let selected := rows.filter fun row => row.source.provision.edition == ref.key &&
        row.source.provision.paragraph == toString p
      (sourceAt? ref 8 p).any fun s =>
        !selected.isEmpty && String.join (selected.map (·.source.quotation)) == s.quotation

#guard ((paragraphOne "1993-03-29")[1]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[2]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[1]?).any fun row =>
  row.source.quotation != textOfRight && row.legacyDeclarationKey == `ruralCooperatives
#guard ((paragraphOne "1993-03-29")[1]?).map (·.key) !=
  ((paragraphOne "1999-03-15")[2]?).map (·.key)
#guard (fullStopSentenceAt? ⟨"cn_01_001", "1999-03-15"⟩ 8 1 1).any
  (·.quotation != textOfRight)
#guard (uniqueSentenceSource? ⟨"cn_01_001", "1999-03-15"⟩ 8 textOfRight).any
  (·.provision.paragraph == "1")

private def rightsRows := rows.filter (·.source.quotation == textOfRight)
#guard rightsRows.length == 6
#guard rightsRows.all fun row =>
  let edges := row.sharedAdjunctAttachments
  edges.length == 2 && (edges.map (·.target)).eraseDups.length == 2 &&
  edges.all (·.distribution == .distributive)

private def rule := boundedRuralRights.model.expected.rule
#guard rule.activeStatus (.established, .established, .negated, .established) == .negated
#guard rule.activeStatus (.established, .undetermined, .established, .established) == .undetermined
#guard match rule.conclusion (.established, .established, .established, .established) with
  | .ok .right => true
  | _ => false

#guard (ruralCooperatives.modelAt .enacted1982).any (fun m => m.expected.1.length == 2)
#guard (ruralCooperatives.modelAt .amended1993).any (fun m => m.expected.1.length == 1)
#guard (ruralCooperatives.modelAt .amended1999).any (fun m => m.expected.1.isEmpty)
