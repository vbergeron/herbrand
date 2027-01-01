//! A certificate being written. Its lines keep their first numbers until it is complete, so that
//! those that are not needed can be removed.

use std::collections::BTreeSet;

use crate::kernel::arith::{Cases, Certificate, Part, Split, Used};

pub struct Tree {
    /// In order, with their numbers.
    lines: Vec<(usize, Vec<Part>)>,
    branches: Option<Box<Branches>>,
    /// The lines from before this tree that it uses.
    needs: BTreeSet<usize>,
}

pub struct Branches {
    /// The number of the line that each side starts with.
    pub line: usize,
    pub split: Split,
    pub low: Tree,
    pub high: Tree,
}

fn used(parts: &[Part]) -> impl Iterator<Item = usize> {
    parts.iter().flat_map(|p| &p.product).filter_map(|used| match used {
        Used::Line(i) => Some(*i),
        _ => None,
    })
}

impl Tree {
    /// The last line is absurd.
    pub fn end(mut lines: Vec<(usize, Vec<Part>)>) -> Tree {
        let (number, parts) = lines.pop().expect("there is an absurd line");
        let needs = used(&parts).collect();
        Tree { lines: vec![(number, parts)], branches: None, needs }.after(lines)
    }

    /// Both sides of `branches` are absurd.
    pub fn cases(lines: Vec<(usize, Vec<Part>)>, branches: Branches) -> Tree {
        let mut needs = &branches.low.needs | &branches.high.needs;
        needs.remove(&branches.line);
        Tree { lines: vec![], branches: Some(Box::new(branches)), needs }.after(lines)
    }

    /// Adds the lines that it needs, among these.
    pub fn after(mut self, lines: Vec<(usize, Vec<Part>)>) -> Tree {
        for (number, parts) in lines.into_iter().rev() {
            if self.needs.remove(&number) {
                self.needs.extend(used(&parts));
                self.lines.insert(0, (number, parts));
            }
        }
        self
    }

    pub fn uses(&self, line: usize) -> bool {
        self.needs.contains(&line)
    }

    pub fn finish(self) -> Certificate {
        self.number(&mut vec![])
    }

    /// `before` contains the old numbers of the lines that are kept.
    fn number(self, before: &mut Vec<usize>) -> Certificate {
        let length = before.len();
        let mut lines = Vec::new();
        for (number, mut parts) in self.lines {
            for used in parts.iter_mut().flat_map(|p| &mut p.product) {
                if let Used::Line(i) = used {
                    *i = before.iter().position(|n| n == i).expect("a line that is used is kept");
                }
            }
            lines.push(parts);
            before.push(number);
        }
        let cases = self.branches.map(|b| {
            let mut side = |tree: Tree| {
                before.push(b.line);
                let certificate = tree.number(before);
                before.pop();
                certificate
            };
            Box::new(Cases { split: b.split, low: side(b.low), high: side(b.high) })
        });
        before.truncate(length);
        Certificate { lines, cases }
    }
}
