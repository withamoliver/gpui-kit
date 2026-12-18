use gpui::{App, FontWeight, HighlightStyle, Hsla, SharedString};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use serde_repr::{Deserialize_repr, Serialize_repr};
use std::{
    collections::HashMap,
    ops::Deref,
    sync::{
        Arc, LazyLock, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

use anyhow::Result;

use crate::{ActiveTheme, DEFAULT_THEME_COLORS, ThemeMode, highlighter::languages};

pub(super) const HIGHLIGHT_NAMES: [&str; 41] = [
    "attribute",
    "boolean",
    "comment",
    "comment.doc",
    "constant",
    "constructor",
    "embedded",
    "emphasis",
    "emphasis.strong",
    "enum",
    "function",
    "hint",
    "keyword",
    "label",
    "link_text",
    "link_uri",
    "number",
    "operator",
    "predictive",
    "preproc",
    "primary",
    "property",
    "punctuation",
    "punctuation.bracket",
    "punctuation.delimiter",
    "punctuation.list_marker",
    "punctuation.special",
    "string",
    "string.escape",
    "string.regex",
    "string.special",
    "string.special.symbol",
    "tag",
    "tag.doctype",
    "text.code.span",
    "text.literal",
    "title",
    "type",
    "variable",
    "variable.special",
    "variant",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LanguageConfig {
    pub name: SharedString,
    pub language: Option<tree_sitter::Language>,
    pub injection_languages: Vec<SharedString>,
    pub highlights: SharedString,
    pub injections: SharedString,
    pub locals: SharedString,
}

/// Explicit name for grammar resources; editing rules use `input::language_config::LanguageConfig`.
pub type GrammarConfig = LanguageConfig;

impl LanguageConfig {
    pub fn new(
        name: impl Into<SharedString>,
        language: tree_sitter::Language,
        injection_languages: Vec<SharedString>,
        highlights: &str,
        injections: &str,
        locals: &str,
    ) -> Self {
        Self {
            name: name.into(),
            language: Some(language),
            injection_languages,
            highlights: SharedString::from(highlights.to_string()),
            injections: SharedString::from(injections.to_string()),
            locals: SharedString::from(locals.to_string()),
        }
    }

    /// A plain text language without a grammar, it will never be parsed.
    pub fn plain(name: impl Into<SharedString>) -> Self {
        Self {
            name: name.into(),
            language: None,
            injection_languages: vec![],
            highlights: SharedString::default(),
            injections: SharedString::default(),
            locals: SharedString::default(),
        }
    }

    /// Whether this language has a grammar to parse with.
    pub fn has_grammar(&self) -> bool {
        self.language.is_some()
    }
}

/// Theme for Tree-sitter Highlight
///
/// https://docs.rs/tree-sitter-highlight/0.26.8/tree_sitter_highlight/
#[derive(Debug, Default, Clone, PartialEq, Eq, Hash, JsonSchema, Serialize, Deserialize)]
#[non_exhaustive]
pub struct SyntaxColors {
    pub attribute: Option<ThemeStyle>,
    pub boolean: Option<ThemeStyle>,
    pub comment: Option<ThemeStyle>,
    pub comment_doc: Option<ThemeStyle>,
    pub constant: Option<ThemeStyle>,
    pub constructor: Option<ThemeStyle>,
    pub embedded: Option<ThemeStyle>,
    pub emphasis: Option<ThemeStyle>,
    #[serde(rename = "emphasis.strong")]
    pub emphasis_strong: Option<ThemeStyle>,
    #[serde(rename = "enum")]
    pub enum_: Option<ThemeStyle>,
    pub function: Option<ThemeStyle>,
    pub hint: Option<ThemeStyle>,
    pub keyword: Option<ThemeStyle>,
    pub label: Option<ThemeStyle>,
    #[serde(rename = "link_text")]
    pub link_text: Option<ThemeStyle>,
    #[serde(rename = "link_uri")]
    pub link_uri: Option<ThemeStyle>,
    pub number: Option<ThemeStyle>,
    pub operator: Option<ThemeStyle>,
    pub predictive: Option<ThemeStyle>,
    pub preproc: Option<ThemeStyle>,
    pub primary: Option<ThemeStyle>,
    pub property: Option<ThemeStyle>,
    pub punctuation: Option<ThemeStyle>,
    #[serde(rename = "punctuation.bracket")]
    pub punctuation_bracket: Option<ThemeStyle>,
    #[serde(rename = "punctuation.delimiter")]
    pub punctuation_delimiter: Option<ThemeStyle>,
    #[serde(rename = "punctuation.list_marker")]
    pub punctuation_list_marker: Option<ThemeStyle>,
    #[serde(rename = "punctuation.special")]
    pub punctuation_special: Option<ThemeStyle>,
    pub string: Option<ThemeStyle>,
    #[serde(rename = "string.escape")]
    pub string_escape: Option<ThemeStyle>,
    #[serde(rename = "string.regex")]
    pub string_regex: Option<ThemeStyle>,
    #[serde(rename = "string.special")]
    pub string_special: Option<ThemeStyle>,
    #[serde(rename = "string.special.symbol")]
    pub string_special_symbol: Option<ThemeStyle>,
    pub tag: Option<ThemeStyle>,
    #[serde(rename = "tag.doctype")]
    pub tag_doctype: Option<ThemeStyle>,
    #[serde(rename = "text.code.span")]
    pub text_code_span: Option<ThemeStyle>,
    #[serde(rename = "text.literal")]
    pub text_literal: Option<ThemeStyle>,
    pub title: Option<ThemeStyle>,
    #[serde(rename = "type")]
    pub type_: Option<ThemeStyle>,
    pub variable: Option<ThemeStyle>,
    #[serde(rename = "variable.special")]
    pub variable_special: Option<ThemeStyle>,
    pub variant: Option<ThemeStyle>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, JsonSchema, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum FontStyle {
    Normal,
    Italic,
    Underline,
}

impl From<FontStyle> for gpui::FontStyle {
    fn from(style: FontStyle) -> Self {
        match style {
            FontStyle::Normal => gpui::FontStyle::Normal,
            FontStyle::Italic => gpui::FontStyle::Italic,
            FontStyle::Underline => gpui::FontStyle::Normal,
        }
    }
}

#[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Serialize_repr, Deserialize_repr, JsonSchema)]
#[repr(u16)]
pub enum FontWeightContent {
    Thin = 100,
    ExtraLight = 200,
    Light = 300,
    Normal = 400,
    Medium = 500,
    Semibold = 600,
    Bold = 700,
    ExtraBold = 800,
    Black = 900,
}

impl From<FontWeightContent> for FontWeight {
    fn from(value: FontWeightContent) -> Self {
        match value {
            FontWeightContent::Thin => FontWeight::THIN,
            FontWeightContent::ExtraLight => FontWeight::EXTRA_LIGHT,
            FontWeightContent::Light => FontWeight::LIGHT,
            FontWeightContent::Normal => FontWeight::NORMAL,
            FontWeightContent::Medium => FontWeight::MEDIUM,
            FontWeightContent::Semibold => FontWeight::SEMIBOLD,
            FontWeightContent::Bold => FontWeight::BOLD,
            FontWeightContent::ExtraBold => FontWeight::EXTRA_BOLD,
            FontWeightContent::Black => FontWeight::BLACK,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, JsonSchema, Serialize, Deserialize)]
pub struct ThemeStyle {
    color: Option<Hsla>,
    font_style: Option<FontStyle>,
    font_weight: Option<FontWeightContent>,
}

impl From<ThemeStyle> for HighlightStyle {
    fn from(style: ThemeStyle) -> Self {
        HighlightStyle {
            color: style.color,
            font_weight: style.font_weight.map(Into::into),
            font_style: style.font_style.map(Into::into),
            ..Default::default()
        }
    }
}

impl SyntaxColors {
    pub fn style(&self, name: &str) -> Option<HighlightStyle> {
        if name.is_empty() {
            return None;
        }

        let style = match name {
            "attribute" => self.attribute,
            "boolean" => self.boolean,
            "comment" => self.comment,
            "comment.doc" => self.comment_doc,
            "constant" => self.constant,
            "constructor" => self.constructor,
            "embedded" => self.embedded,
            "emphasis" => self.emphasis,
            "emphasis.strong" => self.emphasis_strong,
            "enum" => self.enum_,
            "function" => self.function,
            "hint" => self.hint,
            "keyword" => self.keyword,
            "label" => self.label,
            "link_text" => self.link_text,
            "link_uri" => self.link_uri,
            "number" => self.number,
            "operator" => self.operator,
            "predictive" => self.predictive,
            "preproc" => self.preproc,
            "primary" => self.primary,
            "property" => self.property,
            "punctuation" => self.punctuation,
            "punctuation.bracket" => self.punctuation_bracket,
            "punctuation.delimiter" => self.punctuation_delimiter,
            "punctuation.list_marker" => self.punctuation_list_marker,
            "punctuation.special" => self.punctuation_special,
            "string" => self.string,
            "string.escape" => self.string_escape,
            "string.regex" => self.string_regex,
            "string.special" => self.string_special,
            "string.special.symbol" => self.string_special_symbol,
            "tag" => self.tag,
            "tag.doctype" => self.tag_doctype,
            "text.code.span" => self.text_code_span,
            "text.literal" => self.text_literal,
            "title" => self.title,
            "type" => self.type_,
            "variable" => self.variable,
            "variable.special" => self.variable_special,
            "variant" => self.variant,
            _ => None,
        }
        .map(|s| s.into());

        if style.is_some() {
            return style;
        }

        // Fallback `keyword.modifier` to `keyword`
        if name.contains(".") {
            if let Some(prefix) = name.split(".").next() {
                return self.style(prefix);
            }
        }

        // A name in the highlight vocabulary that the theme leaves unset
        // is still mapped: it renders plain, and does not fall through
        // to an enclosing capture's style. Only names outside the
        // vocabulary do (a typo, or a capture no theme can express) —
        // the tree-sitter-highlight semantics with the vocabulary as
        // the configured highlight list. nvim's default groups and
        // Zed's themes map every standard name, which is why a broad
        // statement capture (`(some_statement) @keyword.directive`, as
        // ecosystem queries write them) never bleeds its colour over
        // the unset names inside the statement there.
        if HIGHLIGHT_NAMES.contains(&name) {
            return Some(HighlightStyle::default());
        }

        None
    }

    #[inline]
    pub fn style_for_index(&self, index: usize) -> Option<HighlightStyle> {
        HIGHLIGHT_NAMES.get(index).and_then(|name| self.style(name))
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Hash, JsonSchema, Serialize, Deserialize)]
pub struct StatusColors {
    #[serde(rename = "error")]
    error: Option<Hsla>,
    #[serde(rename = "error.background")]
    error_background: Option<Hsla>,
    #[serde(rename = "error.border")]
    error_border: Option<Hsla>,
    #[serde(rename = "warning")]
    warning: Option<Hsla>,
    #[serde(rename = "warning.background")]
    warning_background: Option<Hsla>,
    #[serde(rename = "warning.border")]
    warning_border: Option<Hsla>,
    #[serde(rename = "info")]
    info: Option<Hsla>,
    #[serde(rename = "info.background")]
    info_background: Option<Hsla>,
    #[serde(rename = "info.border")]
    info_border: Option<Hsla>,
    #[serde(rename = "success")]
    success: Option<Hsla>,
    #[serde(rename = "success.background")]
    success_background: Option<Hsla>,
    #[serde(rename = "success.border")]
    success_border: Option<Hsla>,
    #[serde(rename = "hint")]
    hint: Option<Hsla>,
    #[serde(rename = "hint.background")]
    hint_background: Option<Hsla>,
    #[serde(rename = "hint.border")]
    hint_border: Option<Hsla>,
    #[serde(rename = "created")]
    created: Option<Hsla>,
    #[serde(rename = "modified")]
    modified: Option<Hsla>,
    #[serde(rename = "deleted")]
    deleted: Option<Hsla>,
}

impl StatusColors {
    #[inline]
    pub fn error(&self, cx: &App) -> Hsla {
        self.error.unwrap_or(cx.theme().red)
    }

    #[inline]
    pub fn error_background(&self, cx: &App) -> Hsla {
        let bg = cx.theme().background;
        self.error_background
            .unwrap_or(bg.blend(self.error(cx).alpha(0.2)))
    }

    #[inline]
    pub fn error_border(&self, cx: &App) -> Hsla {
        self.error_border.unwrap_or(self.error(cx))
    }

    #[inline]
    pub fn warning(&self, cx: &App) -> Hsla {
        self.warning.unwrap_or(cx.theme().yellow)
    }

    #[inline]
    pub fn warning_background(&self, cx: &App) -> Hsla {
        let bg = cx.theme().background;
        self.warning_background
            .unwrap_or(bg.blend(self.warning(cx).alpha(0.2)))
    }

    #[inline]
    pub fn warning_border(&self, cx: &App) -> Hsla {
        self.warning_border.unwrap_or(self.warning(cx))
    }

    #[inline]
    pub fn info(&self, cx: &App) -> Hsla {
        self.info.unwrap_or(cx.theme().blue)
    }

    #[inline]
    pub fn info_background(&self, cx: &App) -> Hsla {
        let bg = cx.theme().background;
        self.info_background
            .unwrap_or(bg.blend(self.info(cx).alpha(0.2)))
    }

    #[inline]
    pub fn info_border(&self, cx: &App) -> Hsla {
        self.info_border.unwrap_or(self.info(cx))
    }

    #[inline]
    pub fn success(&self, cx: &App) -> Hsla {
        self.success.unwrap_or(cx.theme().green)
    }

    #[inline]
    pub fn success_background(&self, cx: &App) -> Hsla {
        let bg = cx.theme().background;
        self.success_background
            .unwrap_or(bg.blend(self.success(cx).alpha(0.2)))
    }

    #[inline]
    pub fn success_border(&self, cx: &App) -> Hsla {
        self.success_border.unwrap_or(self.success(cx))
    }

    #[inline]
    pub fn hint(&self, cx: &App) -> Hsla {
        self.hint.unwrap_or(cx.theme().cyan)
    }

    #[inline]
    pub fn hint_background(&self, cx: &App) -> Hsla {
        let bg = cx.theme().background;
        self.hint_background
            .unwrap_or(bg.blend(self.hint(cx).alpha(0.2)))
    }

    #[inline]
    pub fn hint_border(&self, cx: &App) -> Hsla {
        self.hint_border.unwrap_or(self.hint(cx))
    }

    /// The color for something new, such as an added file or line in version
    /// control. Uses `success` when the theme has no `created` value.
    #[inline]
    pub fn created(&self, cx: &App) -> Hsla {
        self.created.unwrap_or_else(|| self.success(cx))
    }

    /// The color for something changed, such as a modified line in version
    /// control. Uses `warning` when the theme has no `modified` value.
    #[inline]
    pub fn modified(&self, cx: &App) -> Hsla {
        self.modified.unwrap_or_else(|| self.warning(cx))
    }

    /// The color for something removed, such as a deleted line in version
    /// control. Uses `error` when the theme has no `deleted` value.
    #[inline]
    pub fn deleted(&self, cx: &App) -> Hsla {
        self.deleted.unwrap_or_else(|| self.error(cx))
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Hash, JsonSchema, Serialize, Deserialize)]
#[non_exhaustive]
pub struct HighlightThemeStyle {
    #[serde(rename = "editor.background")]
    pub editor_background: Option<Hsla>,
    #[serde(rename = "editor.foreground")]
    pub editor_foreground: Option<Hsla>,
    #[serde(rename = "editor.active_line.background")]
    pub editor_active_line: Option<Hsla>,
    #[serde(rename = "editor.line_number")]
    pub editor_line_number: Option<Hsla>,
    #[serde(rename = "editor.active_line_number")]
    pub editor_active_line_number: Option<Hsla>,
    #[serde(rename = "editor.invisible")]
    pub editor_invisible: Option<Hsla>,
    /// Optional background color for the gutter (line-number column).
    /// Falls back to [`Self::editor_background`] when unset.
    #[serde(rename = "editor.gutter.background")]
    pub editor_gutter_background: Option<Hsla>,
    #[serde(flatten)]
    pub status: StatusColors,
    #[serde(rename = "syntax")]
    pub syntax: SyntaxColors,
}

/// Theme for Tree-sitter Highlight from JSON theme file.
///
/// This json is compatible with the Zed theme format.
///
/// https://zed.dev/docs/extensions/languages#syntax-highlighting
#[derive(Debug, Clone, PartialEq, Eq, Hash, JsonSchema, Serialize, Deserialize)]
#[non_exhaustive]
pub struct HighlightTheme {
    pub name: String,
    #[serde(default)]
    pub appearance: ThemeMode,
    pub style: HighlightThemeStyle,
}

impl Deref for HighlightTheme {
    type Target = SyntaxColors;

    fn deref(&self) -> &Self::Target {
        &self.style.syntax
    }
}

impl HighlightTheme {
    pub fn default_dark() -> Arc<Self> {
        DEFAULT_THEME_COLORS[&ThemeMode::Dark].1.clone()
    }

    pub fn default_light() -> Arc<Self> {
        DEFAULT_THEME_COLORS[&ThemeMode::Light].1.clone()
    }
}

impl gpui_base::input::HighlightStyleResolver for HighlightTheme {
    fn style(&self, name: &str) -> Option<HighlightStyle> {
        self.style.syntax.style(name)
    }
}

/// A factory that produces a fresh Tree-sitter parser and grammar for a language.
///
/// Dynamic grammars (for example WASM-compiled parsers loaded at runtime) register
/// a factory here; when the highlighter needs to parse a buffer it prefers the
/// factory over the statically linked grammar.
pub type LanguageParserFactory =
    Arc<dyn Fn() -> Result<(tree_sitter::Parser, tree_sitter::Language)> + Send + Sync>;

/// A registry entry of compiled highlight queries, tagged with the
/// generation of the registry they were compiled under: a hit accepts
/// the entry only while that generation is still current, so a registration
/// that changed the configuration cannot be served the old queries — not
/// through the insert path, and not through the hit path either.
struct TaggedQueries {
    generation: u64,
    /// The configuration the queries were compiled from: a hit accepts
    /// the entry only when this is the configuration the caller read,
    /// so registration keys that carry different configurations of the
    /// same name cannot serve each other's queries.
    config: GrammarConfig,
    queries: Arc<super::highlighter::CompiledQueries>,
}

/// Registry for code highlighter languages.
pub struct LanguageRegistry {
    languages: Mutex<HashMap<SharedString, GrammarConfig>>,
    parser_factories: Mutex<HashMap<SharedString, LanguageParserFactory>>,
    /// Bumped by every changed registration; see [`Self::generation`].
    generation: AtomicU64,
    /// Compiled highlight queries by language name, so only the first
    /// highlighter of a language pays the compile (which costs tens of
    /// milliseconds for real grammars, an editor's first render would
    /// otherwise stall on it). Cleared by every changed registration.
    compiled_queries: Mutex<HashMap<SharedString, Vec<TaggedQueries>>>,
}

impl LanguageRegistry {
    fn with_default_languages() -> Self {
        Self {
            languages: Mutex::new(
                languages::Language::all()
                    .map(|language| (language.name().into(), language.config()))
                    .collect(),
            ),
            parser_factories: Mutex::new(HashMap::new()),
            generation: AtomicU64::new(0),
            compiled_queries: Mutex::new(HashMap::new()),
        }
    }

    /// Returns the singleton instance of the `LanguageRegistry` with default languages and themes.
    #[cfg(not(target_family = "wasm"))]
    pub fn singleton() -> &'static LazyLock<LanguageRegistry> {
        static INSTANCE: LazyLock<LanguageRegistry> =
            LazyLock::new(LanguageRegistry::with_default_languages);
        &INSTANCE
    }

    #[cfg(target_family = "wasm")]
    pub fn singleton() -> &'static LazyLock<LanguageRegistry> {
        thread_local! {
            static INSTANCE: &'static LazyLock<LanguageRegistry> = {
                let registry: LazyLock<LanguageRegistry> =
                    LazyLock::new(LanguageRegistry::with_default_languages);
                Box::leak(Box::new(registry))
            };
        }
        INSTANCE.with(|registry| *registry)
    }

    /// Registers a new language configuration to the registry.
    ///
    /// The insert and the generation bump happen under one hold of
    /// the languages lock, and the bump precedes the cache clear —
    /// but a reader samples the generation outside that lock, so it
    /// can still pair an old generation with the new configuration.
    /// The protocol that makes this safe is the builders': sample
    /// the generation first, read the configuration, and reject the
    /// result if the generation moved; the entries are tagged with
    /// the generation they were compiled under, and a hit accepts
    /// one only while that generation is current.  An unchanged
    /// registration keeps both the cache and the generation:
    /// languages are re-registered on every start-up path, and
    /// dropping the cache for a config that did not change would
    /// only recompile it.
    pub fn register(&self, lang: &str, config: &GrammarConfig) {
        let changed = {
            let mut languages = self.languages.lock().unwrap();
            let changed = languages.get(lang).is_none_or(|old| *old != *config);
            if changed {
                languages.insert(lang.to_string().into(), config.clone());
                self.generation.fetch_add(1, Ordering::Relaxed);
            }
            changed
        };
        if changed {
            self.compiled_queries.lock().unwrap().clear();
        }
    }

    /// Registers a parser factory for a dynamically loaded language.
    ///
    /// The factory takes precedence over the language's statically linked grammar
    /// whenever a buffer in that language is parsed.  The factory and the
    /// generation move together for the same reason the configuration
    /// and the generation do in [`Self::register`].
    pub fn register_parser_factory(&self, lang: &str, factory: LanguageParserFactory) {
        {
            let mut factories = self.parser_factories.lock().unwrap();
            factories.insert(lang.to_string().into(), factory);
            self.generation.fetch_add(1, Ordering::Relaxed);
        }
        self.compiled_queries.lock().unwrap().clear();
    }

    /// Whether `name`'s highlight queries are compiled and current: a
    /// build of the language's first highlighter compiles them, and a
    /// changed registration drops them.  The name is resolved the way
    /// [`Self::language`] resolves it (aliases included), and an entry
    /// is served only to the configuration it was compiled from, so
    /// registration keys that share a name with different
    /// configurations each keep their own.
    #[must_use]
    pub fn has_compiled_queries(&self, name: &str) -> bool {
        let Some(config) = self.language(name) else {
            return false;
        };
        let cache = self.compiled_queries.lock().unwrap();
        let generation = self.generation();
        cache.get(&config.name).is_some_and(|entries| {
            entries
                .iter()
                .any(|tagged| tagged.generation == generation && tagged.config == config)
        })
    }

    /// Drops every compiled highlight query, so the next highlighter of
    /// each language compiles its queries again.  The generation moves
    /// with the drop, so a build already in flight cannot insert its
    /// result after the clear.
    pub fn clear_compiled_queries(&self) {
        self.generation.fetch_add(1, Ordering::Relaxed);
        self.compiled_queries.lock().unwrap().clear();
    }

    /// The compiled highlight queries for `config`'s language, compiling and
    /// caching them on first use.  `generation` is the generation the
    /// caller read the config under.
    ///
    /// A hit is served only while the entry's generation is the current
    /// one and the entry was compiled from the caller's configuration,
    /// and an insert happens only when the generation is still the one
    /// the caller sampled, so a registration or a clear that ran anywhere
    /// between the sample and here cannot be served — or store — queries
    /// compiled from a configuration the registry no longer holds.  The
    /// entries under one name are few (one per configuration sharing
    /// it), so the scan is short.
    pub(crate) fn compiled_queries(
        &self,
        generation: u64,
        config: &GrammarConfig,
        grammar: &tree_sitter::Language,
    ) -> Result<Arc<super::highlighter::CompiledQueries>> {
        {
            let cache = self.compiled_queries.lock().unwrap();
            if let Some(entries) = cache.get(&config.name)
                && let Some(tagged) = entries.iter().find(|tagged| {
                    tagged.generation == self.generation() && tagged.config == *config
                })
            {
                return Ok(tagged.queries.clone());
            }
        }
        let compiled = Arc::new(super::highlighter::compile_queries(config, grammar)?);
        {
            let mut cache = self.compiled_queries.lock().unwrap();
            if self.generation() == generation {
                let entries = cache.entry(config.name.clone()).or_default();
                // One entry per configuration: a rebuild of the same
                // configuration replaces its own, and two configurations
                // sharing the name keep theirs.
                match entries.iter_mut().find(|tagged| tagged.config == *config) {
                    Some(tagged) => tagged.queries = compiled.clone(),
                    None => entries.push(TaggedQueries {
                        generation,
                        config: config.clone(),
                        queries: compiled.clone(),
                    }),
                }
            }
        }
        Ok(compiled)
    }

    /// A counter that changes whenever a language or parser factory
    /// registration changes what the registry holds, so caches of
    /// highlighted output can tell when a language they could not resolve
    /// before may now resolve.  An unchanged registration leaves it be.
    pub(crate) fn generation(&self) -> u64 {
        self.generation.load(Ordering::Relaxed)
    }

    /// Returns a fresh parser and grammar for `name`, preferring a registered
    /// parser factory over the statically linked grammar.
    pub(crate) fn parser(
        &self,
        name: &str,
    ) -> Result<(tree_sitter::Parser, tree_sitter::Language)> {
        let config = self
            .language(name)
            .ok_or_else(|| anyhow::anyhow!("language {name:?} is not registered"))?;
        // Bind the clone in its own statement so the guard is dropped before
        // calling the factory. Otherwise a factory that re-enters the registry
        // self-deadlocks on the non-reentrant mutex, every call is serialized
        // behind the factory, and a panicking factory poisons the singleton.
        let factory = self
            .parser_factories
            .lock()
            .unwrap()
            .get(&config.name)
            .cloned();
        if let Some(factory) = factory {
            return factory();
        }

        let language = config
            .language
            .ok_or_else(|| anyhow::anyhow!("language {name:?} has no grammar"))?;
        Ok((tree_sitter::Parser::new(), language))
    }

    /// Returns whether `name` can produce a parser, either through a registered
    /// parser factory or a statically linked grammar.
    pub(crate) fn has_parser(&self, name: &str) -> bool {
        let Some(config) = self.language(name) else {
            return false;
        };

        config.language.is_some()
            || self
                .parser_factories
                .lock()
                .unwrap()
                .contains_key(&config.name)
    }

    /// Returns the grammar for `name`, preferring a registered parser factory.
    pub(crate) fn grammar(&self, name: &str) -> Result<tree_sitter::Language> {
        Ok(self.parser(name)?.1)
    }

    pub(crate) fn editing_language_name(&self, name: &str) -> SharedString {
        self.languages
            .lock()
            .unwrap()
            .get_key_value(name)
            .map(|(name, _)| name.clone())
            .unwrap_or_else(|| super::language_name(name))
    }

    /// Returns a list of all registered language names.
    pub fn languages(&self) -> Vec<SharedString> {
        self.languages.lock().unwrap().keys().cloned().collect()
    }

    /// Returns the language configuration for the given language name.
    pub fn language(&self, name: &str) -> Option<GrammarConfig> {
        let languages = self.languages.lock().unwrap();
        languages.get(name).cloned().or_else(|| {
            languages::Language::from_name(name)
                .and_then(|language| languages.get(language.name()).cloned())
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::highlighter::GrammarConfig;

    #[test]
    fn registrations_preserve_exact_names_before_alias_fallback() {
        let registry = super::LanguageRegistry {
            languages: std::sync::Mutex::new(std::collections::HashMap::new()),
            parser_factories: std::sync::Mutex::new(std::collections::HashMap::new()),
            generation: std::sync::atomic::AtomicU64::new(0),
            compiled_queries: std::sync::Mutex::new(std::collections::HashMap::new()),
        };
        registry.register("json", &GrammarConfig::plain("canonical"));
        assert_eq!(registry.language("jsonc").unwrap().name, "canonical");
        registry.register("jsonc", &GrammarConfig::plain("custom alias"));
        registry.register("JSON", &GrammarConfig::plain("custom uppercase"));
        assert_eq!(registry.language("json").unwrap().name, "canonical");
        assert_eq!(registry.language("jsonc").unwrap().name, "custom alias");
        assert_eq!(registry.language("JSON").unwrap().name, "custom uppercase");
        assert!(registry.language("Json").is_none());
        let mut names = registry.languages();
        names.sort();
        assert_eq!(names, vec!["JSON", "json", "jsonc"]);
        assert_eq!(registry.editing_language_name("jsonc"), "jsonc");
        assert_eq!(registry.editing_language_name("JSON"), "JSON");
        assert_eq!(registry.editing_language_name("pyi"), "python");
    }

    #[cfg(not(feature = "tree-sitter-typescript"))]
    #[test]
    fn custom_canonical_registration_does_not_enable_disabled_aliases() {
        let registry = super::LanguageRegistry {
            languages: std::sync::Mutex::new(std::collections::HashMap::new()),
            parser_factories: std::sync::Mutex::new(std::collections::HashMap::new()),
            generation: std::sync::atomic::AtomicU64::new(0),
            compiled_queries: std::sync::Mutex::new(std::collections::HashMap::new()),
        };
        registry.register("typescript", &GrammarConfig::plain("typescript"));
        assert!(registry.language("ts").is_none());
        registry.register("ts", &GrammarConfig::plain("custom"));
        assert_eq!(registry.language("ts").unwrap().name, "custom");
    }

    /// A name in the highlight vocabulary that the theme leaves unset is
    /// still mapped: it resolves to a plain style instead of absent, so
    /// the innermost capture wins over an enclosing capture instead of
    /// falling through to it. Names outside the vocabulary still resolve
    /// to none and fall through.
    #[test]
    fn unset_vocabulary_names_resolve_to_a_plain_style() {
        let syntax = super::SyntaxColors::default();
        // Dotless, dotted, and a dotted name whose style comes from the
        // prefix fallback: all vocabulary names.
        for name in [
            "variable",
            "punctuation.bracket",
            "function.macro",
            "keyword.directive",
        ] {
            assert_eq!(
                syntax.style(name),
                Some(gpui::HighlightStyle::default()),
                "{name} resolves to a plain style"
            );
        }
        // Outside the vocabulary, alone or by prefix: still absent.
        for name in ["", "nonsense", "character.special", "markup.raw.block"] {
            assert_eq!(syntax.style(name), None, "{name} is outside the vocabulary");
        }
    }

    /// A field the theme sets keeps its own style, and the dotted
    /// fallback keeps working through it.
    #[test]
    fn a_set_field_still_wins_over_the_plain_default() {
        let syntax = super::SyntaxColors {
            keyword: Some(super::ThemeStyle {
                color: Some(gpui::red()),
                font_style: None,
                font_weight: None,
            }),
            ..super::SyntaxColors::default()
        };
        assert_eq!(
            syntax.style("keyword").and_then(|style| style.color),
            Some(gpui::red())
        );
        assert_eq!(syntax.style("keyword"), syntax.style("keyword.directive"));
    }

    #[test]
    fn public_language_lookup_retains_case_sensitive_aliases() {
        use super::languages::Language;
        assert_eq!(Language::from_str("jsonc"), Language::Json);
        assert_eq!(Language::from_str("JSON"), Language::Plain);
        assert_eq!(Language::from_str("pyi"), Language::Plain);
        #[cfg(feature = "tree-sitter-typescript")]
        {
            assert_eq!(Language::from_str("typescript"), Language::TypeScript);
            assert_eq!(Language::from_str("ts"), Language::TypeScript);
        }
    }

    #[test]
    fn test_registry() {
        use super::LanguageRegistry;
        let registry = LanguageRegistry::singleton();
        registry.register(
            "foo",
            &GrammarConfig::new("foo", tree_sitter_json::LANGUAGE.into(), vec![], "", "", ""),
        );

        assert!(registry.language("foo").is_some());
        assert!(registry.language("json").is_some());
        assert!(registry.language("text").is_some());
        assert!(registry.language("unknown").is_none());

        #[cfg(feature = "tree-sitter-rust")]
        {
            assert!(registry.language("rust").is_some());
            assert!(registry.language("rs").is_some());
        }
        #[cfg(not(feature = "tree-sitter-rust"))]
        {
            assert!(registry.language("rust").is_none());
            assert!(registry.language("rs").is_none());
        }

        #[cfg(feature = "tree-sitter-javascript")]
        {
            assert!(registry.language("javascript").is_some());
            assert!(registry.language("js").is_some());
        }
        #[cfg(not(feature = "tree-sitter-javascript"))]
        {
            assert!(registry.language("javascript").is_none());
            assert!(registry.language("js").is_none());
        }
    }

    #[test]
    fn dynamic_language_uses_registered_parser_factory() {
        use std::sync::{
            Arc,
            atomic::{AtomicBool, Ordering},
        };

        use super::LanguageRegistry;

        let registry = LanguageRegistry::singleton();
        let called = Arc::new(AtomicBool::new(false));
        registry.register(
            "__dynamic_json__",
            &GrammarConfig::new(
                "__dynamic_json__",
                tree_sitter_json::LANGUAGE.into(),
                vec![],
                "",
                "",
                "",
            ),
        );
        registry.register_parser_factory("__dynamic_json__", {
            let called = called.clone();
            Arc::new(move || {
                called.store(true, Ordering::Relaxed);
                Ok((
                    tree_sitter::Parser::new(),
                    tree_sitter_json::LANGUAGE.into(),
                ))
            })
        });

        let (_, language) = registry.parser("__dynamic_json__").unwrap();

        assert!(called.load(Ordering::Relaxed));
        assert_eq!(language, tree_sitter_json::LANGUAGE.into());
    }

    #[test]
    fn factory_only_language_highlights_without_static_grammar() {
        use std::sync::{
            Arc,
            atomic::{AtomicBool, Ordering},
        };

        use super::LanguageRegistry;
        use crate::highlighter::SyntaxHighlighter;

        let registry = LanguageRegistry::singleton();
        let called = Arc::new(AtomicBool::new(false));
        // No statically linked grammar: `language` is `None`, so the grammar can
        // only come from the registered factory.
        registry.register(
            "__dynamic_factory_only__",
            &GrammarConfig::plain("__dynamic_factory_only__"),
        );
        assert!(
            !registry
                .language("__dynamic_factory_only__")
                .unwrap()
                .has_grammar()
        );
        registry.register_parser_factory("__dynamic_factory_only__", {
            let called = called.clone();
            Arc::new(move || {
                called.store(true, Ordering::Relaxed);
                Ok((
                    tree_sitter::Parser::new(),
                    tree_sitter_json::LANGUAGE.into(),
                ))
            })
        });

        let highlighter = SyntaxHighlighter::new("__dynamic_factory_only__");

        assert!(called.load(Ordering::Relaxed));
        assert_eq!(highlighter.language().as_ref(), "__dynamic_factory_only__");
    }
}

#[cfg(all(test, feature = "tree-sitter-languages"))]
mod query_cache_tests {
    use super::*;

    /// A registry of the test's own: the compiled-query cache is part of
    /// the registry, so a local one keeps the test off the global
    /// singleton's cache (which parallel tests clear by registering).
    fn registry() -> LanguageRegistry {
        LanguageRegistry {
            languages: std::sync::Mutex::new(std::collections::HashMap::new()),
            parser_factories: std::sync::Mutex::new(std::collections::HashMap::new()),
            generation: std::sync::atomic::AtomicU64::new(0),
            compiled_queries: std::sync::Mutex::new(std::collections::HashMap::new()),
        }
    }

    /// A configuration with a real grammar, whose query compile is the
    /// cost the cache exists to pay once.
    fn config() -> GrammarConfig {
        GrammarConfig::new(
            "c-query-cache-test",
            tree_sitter_c::LANGUAGE.into(),
            Vec::new(),
            "(primitive_type) @type\n(identifier) @variable\n",
            "",
            "",
        )
    }

    fn compiled(registry: &LanguageRegistry) -> Arc<super::super::highlighter::CompiledQueries> {
        let config = config();
        let generation = registry.generation();
        registry
            .compiled_queries(generation, &config, &tree_sitter_c::LANGUAGE.into())
            .expect("the queries compile")
    }

    /// The cache hands every caller the same compiled queries, so only the
    /// first highlighter of a language pays the compile.
    #[test]
    fn compiled_queries_are_compiled_once_per_language() {
        let registry = registry();
        registry.register("c-query-cache-test", &config());
        let first = compiled(&registry);
        let second = compiled(&registry);
        assert!(
            std::sync::Arc::ptr_eq(&first, &second),
            "the second caller gets the cached compilation"
        );
    }

    /// The introspection the cache's users see: whether a language's
    /// queries are compiled and current, and dropping them.
    #[test]
    fn compiled_queries_are_visible_and_droppable() {
        let registry = registry();
        registry.register("c-query-cache-test", &config());
        assert!(
            !registry.has_compiled_queries("c-query-cache-test"),
            "nothing is compiled before the first highlighter"
        );
        let _ = compiled(&registry);
        assert!(
            registry.has_compiled_queries("c-query-cache-test"),
            "the first highlighter's build compiled them"
        );
        registry.clear_compiled_queries();
        assert!(
            !registry.has_compiled_queries("c-query-cache-test"),
            "the clear dropped them"
        );
    }

    /// The introspection resolves the name the way `language` does: an
    /// alias of a registered configuration reports that configuration's
    /// queries, not the raw key's.
    #[test]
    fn compiled_queries_are_visible_through_an_alias() {
        let registry = registry();
        let config = config();
        registry.register("c-query-cache-alias", &config);
        let _ = compiled(&registry);
        assert!(
            registry.has_compiled_queries("c-query-cache-alias"),
            "the alias key reports the compiled queries"
        );
        assert!(
            !registry.has_compiled_queries("a-name-never-registered"),
            "an unregistered name reports nothing"
        );
    }

    /// Registering a language again with a changed configuration drops
    /// its compiled queries, so the new configuration cannot be served
    /// the old ones; registering the same configuration again keeps them.
    #[test]
    fn a_changed_registration_clears_the_compiled_query_cache() {
        let registry = registry();
        registry.register("c-query-cache-test", &config());
        let before = compiled(&registry);
        // The same configuration again: kept.
        registry.register("c-query-cache-test", &config());
        assert!(
            std::sync::Arc::ptr_eq(&before, &compiled(&registry)),
            "an unchanged registration keeps the compiled queries"
        );
        // A different highlight query under the same name: recompiled.
        let mut changed = config();
        changed.highlights = "(primitive_type) @type\n".into();
        registry.register("c-query-cache-test", &changed);
        assert!(
            !std::sync::Arc::ptr_eq(&before, &compiled(&registry)),
            "a changed registration compiles its queries again"
        );
    }
}

#[cfg(all(test, feature = "tree-sitter-languages"))]
mod shared_name_tests {
    use super::*;
    use crate::highlighter::SyntaxHighlighter;
    use gpui_base::input::HighlightStyleResolver;

    /// A resolver that colours `type` captures and nothing else, so the
    /// two queries below are told apart by what they style.
    struct TypesOnly(HighlightStyle);

    impl HighlightStyleResolver for TypesOnly {
        fn style(&self, name: &str) -> Option<HighlightStyle> {
            (name == "type").then(|| self.0)
        }
    }

    /// Two registration keys may carry configurations that share a name
    /// with different highlight queries: each key's highlighters are
    /// served its own configuration's queries, not whichever compiled
    /// first.  The first key's query captures the primitive type (the
    /// `int` is coloured); the second's captures identifiers only (it is
    /// not).  The registration keys are this test's alone, so the
    /// process-wide registry it must build through is safe to touch.
    #[test]
    fn registration_keys_sharing_a_name_keep_their_own_queries() {
        let registry = LanguageRegistry::singleton();
        let first = GrammarConfig::new(
            "c-shared-name",
            tree_sitter_c::LANGUAGE.into(),
            Vec::new(),
            "(primitive_type) @type\n",
            "",
            "",
        );
        let mut second = first.clone();
        second.highlights = "(identifier) @variable\n".into();
        registry.register("c-shared-name-first", &first);
        registry.register("c-shared-name-second", &second);

        let code = "int width = 10;\n";
        let resolver = TypesOnly(HighlightStyle {
            color: Some(gpui::Hsla {
                h: 0.1,
                s: 0.5,
                l: 0.5,
                a: 1.,
            }),
            ..Default::default()
        });
        let coloured = |key: &str| {
            let mut highlighter = SyntaxHighlighter::new(key);
            highlighter.update(None, &ropey::Rope::from_str(code), None);
            let styles = highlighter.styles(&(0..code.len()), &resolver);
            styles.iter().any(|(_, style)| style.color.is_some())
        };
        assert!(
            coloured("c-shared-name-first"),
            "the first key's query styles the primitive type"
        );
        assert!(
            !coloured("c-shared-name-second"),
            "the second key's query styles nothing the resolver colours"
        );
    }

    /// The two keys keep their entries: building the first again after
    /// the second reuses the first's compiled queries instead of
    /// compiling a third time.  Proven on a local registry, where the
    /// compiled handles are reachable.
    #[test]
    fn registration_keys_sharing_a_name_reuse_their_own_entries() {
        let registry = local_registry();
        let first = GrammarConfig::new(
            "c-shared-name",
            tree_sitter_c::LANGUAGE.into(),
            Vec::new(),
            "(primitive_type) @type\n",
            "",
            "",
        );
        let mut second = first.clone();
        second.highlights = "(identifier) @variable\n".into();
        registry.register("c-shared-name-first", &first);
        registry.register("c-shared-name-second", &second);
        let grammar = tree_sitter_c::LANGUAGE.into();

        let compile = |config: &GrammarConfig| {
            let generation = registry.generation();
            registry
                .compiled_queries(generation, config, &grammar)
                .expect("the queries compile")
        };
        let first_again = compile(&first);
        let _second = compile(&second);
        let first_returned = compile(&first);
        assert!(
            std::sync::Arc::ptr_eq(&first_again, &first_returned),
            "building the first key again reused its own entry"
        );
    }

    fn local_registry() -> LanguageRegistry {
        LanguageRegistry {
            languages: std::sync::Mutex::new(std::collections::HashMap::new()),
            parser_factories: std::sync::Mutex::new(std::collections::HashMap::new()),
            generation: std::sync::atomic::AtomicU64::new(0),
            compiled_queries: std::sync::Mutex::new(std::collections::HashMap::new()),
        }
    }
}
